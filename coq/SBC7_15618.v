(* SBC7_15618.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15618) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15618_00 : ~halts (TM_from_str "1RB1LC_1LA1LE_0RD---_1LG1RE_0RG0LF_1RC1LA_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15618_01 : ~halts (TM_from_str "1RB1LC_1LA1LE_0RD0LG_1LG0RE_0LC1RF_0RE0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_0LD0RG_1RG0LE_0RC1LF_0LE0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15618_02 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD---_1RB0LG_0LF1RE_0LB0RD_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD---_1LB0RG_0RF1LE_0RB0LD_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15618_03 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD---_1RE0LB_0RF0LD_1LF1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD---_1LE0RB_0LF0RD_1RF1LG_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15618_04 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD---_1RE0LB_0RG0RF_1RG0LC_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD---_1LE0RB_0LG0LF_1LG0RC_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15618_05 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LG_1RD0RE_1LF0RF_0LB0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0RG_1LD0LE_1RF0LF_0RB0LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15618_06 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_0LB0LF_0LC1RE_1LC0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_0RB0RF_0RC1LE_1RC0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15618_07 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_0LB0LF_0LC1RE_1LC0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_0RB0RF_0RC1LE_1RC0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15618_08 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RA_0LB0LF_0LC1RE_1LG0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LA_0RB0RF_0RC1LE_1RG0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_15618_09 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0RE_0LE0LG_1RF0LC_0RC1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0LE_0RE0RG_1LF0RC_0LC1LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15618_10 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD1LD_1LB0LG_---0RF_0RD1RF_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD1RD_1RB0RG_---0LF_0LD1LF_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15618_11 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD1LG_0RB0LC_0LF1RE_1LA0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD1RG_0LB0RC_0RF1LE_1RA0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15618_12 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD1LG_1RB0LC_0LF1RE_---0RA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD1RG_1LB0RC_0RF1LE_---0LA_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15618_13 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD1LF_1LB0RE_1RC1RD_---1LG_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RE_1LD1RF_1RB0LE_1LC1LD_---1RG_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_15618_14 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD---_1RE0LG_0RF0LA_1LG0RG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD---_1LE0RG_0LF0RA_1RG0LG_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.
