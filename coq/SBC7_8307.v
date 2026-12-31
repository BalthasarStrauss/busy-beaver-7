(* SBC7_8307.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8307) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8307_00 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RC_0RB1RB_1LF0RB_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LC_0LB1LB_1RF0LB_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_8307_01 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_0LC0RD_---1RF_0RB0LA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LG_0RC0LD_---1LF_0LB0RA_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_8307_02 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_0LC0RD_---1RF_0RB0LA_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LG_0RC0LD_---1LF_0LB0RA_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_8307_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD---_1LE0RB_1LA0RF_1RG1RB_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_8307_04 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RA_1RB0LA_---1LF_1RF1RG_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8307_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RB_1LG1RE_1LF0RF_1LG0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8307_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RF_1LG1LB_0LB1RF_0RC0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8307_07 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RF_1RE0LD_0LA0RB_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8307_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RF_1RE0LD_0LA0RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8307_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RF_1RE0LD_0LA0RB_0RE0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8307_10 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RF_1RE0LD_0LA0RB_0RE1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8307_11 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RF_1RE0LD_0LA0RB_0RE1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_8307_12 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RF_1RF1LB_0LB0LG_0RC0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8307_13 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD1LF_0RB0LA_0LD---_1RG1RF_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_8307_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD1LF_0RB0LA_0LD---_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
