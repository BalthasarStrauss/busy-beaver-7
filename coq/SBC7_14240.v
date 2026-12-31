(* SBC7_14240.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14240) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14240_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LE1LD_0LB1LG_0RA0LC_1RE0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RE1RD_0RB1RG_0LA0RC_1LE0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_14240_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_14240_02 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LE1LD_0LC0LG_1LA0LA_0RA1RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RE1RD_0RC0RG_1RA0RA_0LA1LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_14240_03 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LE1LD_0LC0RG_1LF0LA_0RA0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RE1RD_0RC0LG_1RF0RA_0LA0LD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_14240_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LE1LD_0LC0RG_1LF0LE_0RA0RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RE1RD_0RC0LG_1RF0RE_0LA0LD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14240_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LE1LD_1LE1RA_1RE1RD_0RD0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14240_06 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LF1LD_1RE---_0RC1RE_1LG0RA_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RF1RD_1LE---_0LC1LE_1RG0LA_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1;1] [1] [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14240_07 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LG0LD_1LE0RA_1LA1LC_0LC1LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RG0RD_1RE0LA_1RA1RC_0RC1RA_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14240_08 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LG0LD_1LE0RF_1RB0LA_0RB1LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RG0RD_1RE0LF_1LB0RA_0LB1RE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14240_09 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LG0LD_1LE1LA_0RD0LA_0RB1LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RG0RD_1RE1RA_0LD0RA_0LB1RE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14240_10 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LG0LD_1LE1LA_1RB0LA_0RB1LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RG0RD_1RE1RA_1LB0RA_0LB1RE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14240_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LG0LD_1LE1LE_1RB0LA_0RB1LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RG0RD_1RE1RE_1LB0RA_0LB1RE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14240_12 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RD1LC_0LG0LE_---1LA_0LC1LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1LD1RC_0RG0RE_---1RA_0RC1RD_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14240_13 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14240_14 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RE0LD_1LC0RB_0LD0RA_0RE0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
