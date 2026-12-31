(* SBC7_19830.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19830) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19830_00 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RF_0LE0LA_0RF0LC_1RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19830_01 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RF_0LE0LA_0RF1LE_1RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19830_02 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RF_1RB0LA_0RF0LC_1RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19830_03 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RF_1RB0LA_0RF1LE_1RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19830_04 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RF_1RC0LA_0RF1RD_1RA0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19830_05 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RF_1RC1RA_1LD0LE_1RB0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19830_06 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RF_1RC1RA_1LD0LE_1RB0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19830_07 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LG_0RC0LA_0LF---_1LC0LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1RG_0LC0RA_0RF---_1RC0RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19830_08 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1RB_---0LA_1LF0LD_1LA1LA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1LB_---0RA_1RF0RD_1RA1RA_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19830_09 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1RD_1LF0LE_0LA1LB_1RB0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1LD_1RF0RE_0RA1RB_1LB0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [0] [0] [1;1;1;0] [1;1;1;1] [0;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19830_10 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0LA_0LC---_1LB1LF_1RG1RA_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19830_11 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RB_0LA0RC_0LA1RF_1LF0LE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19830_12 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RE_1LE0RA_1RF1LE_---0LG_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19830_13 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RC_0LA1LB_1RA0LF_0RC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LC_0RA1RB_1LA0RF_0LC0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19830_14 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RE_0LA1LB_0LF1LG_1RG0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LE_0RA1RB_0RF1RG_1LG0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
