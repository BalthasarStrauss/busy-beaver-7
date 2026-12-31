(* SBC7_13454.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13454) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_13454_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LA_0RE0LG_0RF---_1RG0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RA_0LE0RG_0LF---_1LG0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D C A [0] [0] [1] [0] [1;0;0;1;0] [0;0;0;1;0] [1;1;0;0;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=111100 d1a=1 *)
Lemma sbc7_13454_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LE_0RE---_1RF0RG_1RA0RF_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_13454_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LE_1RA1RF_1LA1LG_1RD0RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B D [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13454_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RA---_1LE0LF_1RD1LG_0RA1RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LA---_1RE0RF_1LD1RG_0LA1LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13454_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RA1RF_1LE1LC_1RD1LG_---1RD_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LA1LF_1RE1RC_1LD1RG_---1LD_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13454_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LA_---1LE_1LF1RG_1RE0RD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13454_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_0LF0RE_0LC1LG_1RB0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB1RD_0RF0LE_0RC1RG_1LB0RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13454_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_0LF1RE_0RD1LB_1RB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB1RD_0RF1LE_0LD1RB_1LB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13454_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_0LG1LE_0RF---_0LC0RF_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB1RD_0RG1RE_0LF---_0RC0LF_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13454_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1LE0RE_0LC0RF_0LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LB1RD_1RE0LE_0RC0LF_0RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13454_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1RF0LE_1RA0LE_1LG0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13454_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1RF0LE_1RA0LE_1RG0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13454_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1RF0LE_1RA0LE_1RG0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13454_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1RF0LE_1RA0LE_1RG0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13454_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RB1LD_1RF0LE_1RA0LE_1RG0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
