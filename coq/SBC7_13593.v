(* SBC7_13593.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13593) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13593_00 : ~halts (TM_from_str "1RB0LC_1RC1RG_0RD0LF_0LE---_1LA0RA_0RG1RF_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13593_01 : ~halts (TM_from_str "1RB0LC_1RC1RG_0RD0LF_0LE---_1LA0RA_1LB1RF_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13593_02 : ~halts (TM_from_str "1RB0LC_1RC1RG_0RD1LE_1LE1RA_0LF0RB_0LA0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13593_03 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LA0LD_0RE1RC_1RF0RE_1RA1RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13593_04 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD---_1LA0RE_0RA0RF_1RD1RE_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13593_05 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0LF_0LF0LE_1RA1LD_0RA1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13593_06 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13593_07 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13593_08 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LE0LA_1LF0RF_0RC0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13593_09 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LE0LA_1LF0RF_0RC1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13593_10 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LF0LE_0RC0LC_1LE0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13593_11 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LF0LE_1RA1LD_0RA1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_13593_12 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0RE1LC_1LF0LE_0LA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LA_0LE1RC_1RF0RE_0RA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_13593_13 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0RF0LE_0LF0LC_1RF1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13593_14 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1LE0LE_1RA1RF_1LF0RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
