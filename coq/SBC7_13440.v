(* SBC7_13440.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13440) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13440_00 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13440_01 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13440_02 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD1LG_1LA0LB_0RF---_1LD1RF_1RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_0RD1RG_1RA0RB_0LF---_1RD1LF_1LG1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13440_03 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD1LG_1RE1LF_0RF0LA_1LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_0RD1RG_1LE1RF_0LF0RA_1RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_13440_04 : ~halts (TM_from_str "1RB0LC_0RC1RE_0RD1RG_0LE0LA_1LF0LB_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_0LD1LG_0RE0RA_1RF0RB_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_13440_05 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LB0LD_1LA0RG_0RF1LD_1RG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13440_06 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LB0RD_1LE1RG_0LF0LA_0LA0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_13440_07 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LB1RD_0LE0RA_---1LF_1LB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RB1LD_0RE0LA_---1RF_1RB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_13440_08 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0LB_1LA0RE_0RG0RF_1RE1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [1] [1;0;1] [1] [1;1;0;1;0;1] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_13440_09 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RA_1LE0LG_0LF0RA_0RF1RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13440_10 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RE_1RE0LC_1RG1LF_---0LD_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13440_11 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RC1RA_1RF---_1LG1RG_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13440_12 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LG_1LA0LB_1LD0LF_0RF0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RG_1RA0RB_1RD0RF_0LF0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13440_13 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LG_1LA1LD_1LD0LF_0RF0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RG_1RA1RD_1RD0RF_0LF0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13440_14 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1RF_0LE0RA_1RB1RC_0RG---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
