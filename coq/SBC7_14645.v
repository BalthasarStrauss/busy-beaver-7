(* SBC7_14645.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14645) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14645_00 : ~halts (TM_from_str "1RB0RC_1LA1LG_0LF1LD_0LE---_1RF1LC_1RB0LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0RF1RD_0RE---_1LF1RC_1LB0RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14645_01 : ~halts (TM_from_str "1RB0RC_1LA1LG_0RB0LD_0LE0RF_0LF---_1RC1LB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0LB0RD_0RE0LF_0RF---_1LC1RB_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14645_02 : ~halts (TM_from_str "1RB0RC_1LA1LG_0RB0LD_0LE0RG_0LF---_1RC1LB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0LB0RD_0RE0LG_0RF---_1LC1RB_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14645_03 : ~halts (TM_from_str "1RB0RC_1LA1LG_0RD1RC_1LD1LE_0LA0LF_1LB0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0LD1LC_1RD1RE_0RA0RF_1RB0RD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_14645_04 : ~halts (TM_from_str "1RB0RC_1LA1LG_0RE1RD_1LE1RA_1LB1LF_0LE0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RG_0LE1LD_1RE1LA_1RB1RF_0RE0RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [1] [0;1;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14645_05 : ~halts (TM_from_str "1RB0RC_1LA1RB_0RD1RC_1LD1LE_0LB0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LB_0LD1LC_1RD1RE_0RB0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14645_06 : ~halts (TM_from_str "1RB0RC_1LA1RB_1LE0RD_1LC1LA_1LF1LG_0LB0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LB_1RE0LD_1RC1RA_1RF1RG_0RB0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_14645_07 : ~halts (TM_from_str "1RB0RC_1LA1RC_0RG0LD_1LE0RB_1LF1LG_1LA---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [1] [0] [0;1;1] [0] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14645_08 : ~halts (TM_from_str "1RB0RC_1LA1RC_1LD1LA_1LE0RA_1LF0LG_0LB0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LC_1RD1RA_1RE0LA_1RF0RG_0RB0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14645_09 : ~halts (TM_from_str "1RB0RC_1LA1RC_1LD1LA_1LE0RA_1LF1LG_0LB0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LC_1RD1RA_1RE0LA_1RF1RG_0RB0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14645_10 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LE1LB_1RE0RB_1LF1RG_0RD0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14645_11 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LE1LB_1RG0LE_1LG1RF_0RB---_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14645_12 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14645_13 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14645_14 : ~halts (TM_from_str "1RB0RC_1LA1RD_0LF1LB_1RE0RB_1RF0LA_1LE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
