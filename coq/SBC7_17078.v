(* SBC7_17078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17078_00 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RA0LD_1LA---_1RB1LF_0LG0RE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LA0RD_1RA---_1LB1RF_0RG0LE_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17078_01 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RA0LD_1LA---_1RB1LF_1RE0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LA0RD_1RA---_1LB1RF_1LE0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17078_02 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RA0LD_1LA---_1RB1LF_1RE0LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LA0RD_1RA---_1LB1RF_1LE0RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17078_03 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RE0LD_1LA---_1RB1LF_0LB0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LE0RD_1RA---_1LB1RF_0RB0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17078_04 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RE0LD_1LA---_1RB1LF_0LB0LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LE0RD_1RA---_1LB1RF_0RB0RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17078_05 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RE0LD_1LA---_1RB1LF_0LB0LG_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LE0RD_1RA---_1LB1RF_0RB0RG_0RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17078_06 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RE0LD_1LA---_1RB1LF_0LG0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LE0RD_1RA---_1LB1RF_0RG0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17078_07 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RE0LD_1LA---_1RB1LF_1RE0LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_0LE0RD_1RA---_1LB1RF_1LE0RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17078_08 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RE1LB_0RA1RF_0RG0LA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17078_09 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RE1LB_0RA1RF_0RG0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17078_10 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RE1LB_0RG1RF_0RC0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17078_11 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RE1LB_1RG1RF_0RC0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17078_12 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RE1LB_1RG1RF_0RC0RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_17078_13 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LA1LG_0RF---_1RC1RC_0LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17078_14 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LC1LF_1RF---_0RC0LG_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
