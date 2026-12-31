(* SBC7_13348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13348_00 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD1RG_0LG0LE_1LD1LF_1RA---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_13348_01 : ~halts (TM_from_str "1RB0LB_1RC0RD_1RD---_1LE1RB_1RG1LF_0LG0LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LD_1LD---_1RE1LB_1LG1RF_0RG0RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [1] [1] [1] [1] [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13348_02 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD0LA_0RF1LC_1LC1RD_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13348_03 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RG_0LE1LD_0RF1RG_0LA---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13348_04 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RG_0LE1LD_1RF1RG_1RC---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13348_05 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD0LF_0LA0RE_1LD0RB_0LE0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13348_06 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD0RA_0RE1LC_1LA0RG_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_13348_07 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD1LA_---0LE_1LA1LE_1RB1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD1RA_---0RE_1RA1RE_1LB1LG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13348_08 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD1LF_0LA0RE_1LD0RB_0LE0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13348_09 : ~halts (TM_from_str "1RB0LB_1RC0RF_0RD0LF_1LE1RB_0LB1RA_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13348_10 : ~halts (TM_from_str "1RB0LB_1RC0RF_0RD1LF_1LE1RB_0LB1RA_0LD0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13348_11 : ~halts (TM_from_str "1RB0LB_1RC0RG_0LD0LE_1LE0RD_0LA0RF_1RA0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13348_12 : ~halts (TM_from_str "1RB0LB_1RC0RG_0LD0LF_0LA0RE_1LD0RB_1RA0RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_13348_13 : ~halts (TM_from_str "1RB0LB_1RC0RG_0LD1LA_1LD0LE_1LA1LF_1LA---_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_0RD1RA_1RD0RE_1RA1RF_1RA---_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13348_14 : ~halts (TM_from_str "1RB0LB_1RC0RG_0LD1LE_0LA0RE_1LD0RF_1RC1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
