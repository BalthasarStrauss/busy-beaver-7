(* SBC7_15083.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15083) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15083_00 : ~halts (TM_from_str "1RB0RF_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC1RG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC1LG_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15083_01 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD1LA_0LB1RE_---0RF_0LG1RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD1RA_0RB1LE_---0LF_0RG1LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15083_02 : ~halts (TM_from_str "1RB0RF_1RC1LF_1RD---_0LE1RG_0LA0RF_1LD0LG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15083_03 : ~halts (TM_from_str "1RB0RF_1RC1LF_1RD---_0LE1RG_0LA0RF_1LD1RD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15083_04 : ~halts (TM_from_str "1RB0RF_1RC1LF_1RD---_0LE1RG_0LA1RE_1LD0LG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15083_05 : ~halts (TM_from_str "1RB0RF_1RC1LF_1RD---_0LE1RG_0LA1RE_1LD1RD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15083_06 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RB_1RE0LD_1LA1RG_0RE0LC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_15083_07 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RF_1LB0LE_1LG1LA_1RA0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A B [1] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_15083_08 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RG_0LG0LE_---1LA_0RF0LC_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G A [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_15083_09 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RG_0LG0LE_---1LA_1RE0LC_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G A [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15083_10 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LB_1LG0LE_---1LA_1RA0LC_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A B [1] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15083_11 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1RB_1RF1LE_0LC0LE_0RA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_15083_12 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1RF_1LB0LE_0LD1LA_1LG0LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_15083_13 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1RF_1LB0LE_1LD1LA_1LG0LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15083_14 : ~halts (TM_from_str "1RB0RF_1RC1RB_0LD0RA_1LE1RD_0RD1LA_1RG0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
