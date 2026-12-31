(* SBC7_20280.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20280) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20280_00 : ~halts (TM_from_str "1RB1RF_0LC0LE_1RG1LD_1LE0LB_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20280_01 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20280_02 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20280_03 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LE1LD_1LE---_1RF1LB_0RA0RG_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_0RE1RD_1RE---_1LF1RB_0LA0LG_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_20280_04 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LG1LD_1LE---_1RF1LB_0RA0RG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_0RG1RD_1RE---_1LF1RB_0LA0LG_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20280_05 : ~halts (TM_from_str "1RB1RF_0LC0LF_1LA0RD_1RE---_1LB0RF_0RC0LG_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20280_06 : ~halts (TM_from_str "1RB1RF_0LC0LF_1LE0RD_1RC---_0LA1RE_1LB1RG_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_1RE0LD_1LC---_0RA1LE_1RB1LG_1RG0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1100 d1a=- *)
Lemma sbc7_20280_07 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RE1LD_0LB0LE_0RA---_0RG0RC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_1LE1RD_0RB0RE_0LA---_0LG0LC_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1100 d1a=- *)
Lemma sbc7_20280_08 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RE1LD_0LB1RB_0RA---_0RG0RC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_1LE1RD_0RB1LB_0LA---_0LG0LC_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1100 d1a=- *)
Lemma sbc7_20280_09 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RE1LD_0LB1RD_0RA---_0RG0RC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_1LE1RD_0RB1LD_0LA---_0LG0LC_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20280_10 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LA1RD_0RE0LB_1LC0RC_0LF1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RA1LD_0LE0RB_1RC0LC_0RF1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20280_11 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LE1LD_1LE---_1RF1LB_0RA0LE_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0RE1RD_1RE---_1LF1RB_0LA0RE_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20280_12 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1LB0LE_1RF---_0RA1LD_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_0LE1RD_1RB0RE_1LF---_0LA1RD_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20280_13 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1LE0LG_1RA0RC_0RB0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20280_14 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1RE0LB_1RA1LE_0RB0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
