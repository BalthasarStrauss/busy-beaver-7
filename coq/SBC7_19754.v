(* SBC7_19754.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19754) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19754_00 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD1RF_0LA0RB_0LA0RF_0RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19754_01 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD0LG_1LA0LB_0LD0LG_0LF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD0RG_1RA0RB_0RD0RG_0RF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19754_02 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD0RB_0LA0RG_1LD1RF_0RE1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_0RD0LB_0RA0LG_1RD1LF_0LE1RC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19754_03 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD1RA_1LA1LC_1RD0RB_0RC0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=100110 d1a=11 *)
Lemma sbc7_19754_04 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0LF_1LA0LA_0LC0RE_1LG0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0RF_1RA0RA_0RC0LE_1RG0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=100110 d1a=11 *)
Lemma sbc7_19754_05 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0LF_1LA0LG_0LC0RE_1LG0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0RF_1RA0RG_0RC0LE_1RG0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19754_06 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LA0LE_1LF---_0LC0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LA_1RA0RE_1RF---_0RC0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [1] [1;0] [1] [0;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19754_07 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LA0LE_1LF---_0LC0LG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LA_1RA0RE_1RF---_0RC0RG_0RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [1] [1;0] [1] [0;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19754_08 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LA0LE_1LF---_0LG0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LA_1RA0RE_1RF---_0RG0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [1] [1;0] [1] [0;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19754_09 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LA0RE_1LF0LG_0LC0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LA_1RA0LE_1RF0RG_0RC0RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [1] [1;0] [1] [0;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19754_10 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LA0RE_1LF0LG_0LC0LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LA_1RA0LE_1RF0RG_0RC0RC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19754_11 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LA0RG_1LF---_0LC0LC_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LA_1RA0LG_1RF---_0RC0RC_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [1] [1;0] [1] [0;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19754_12 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LA1LE_1LF---_0LC0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LA_1RA1RE_1RF---_0RC0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19754_13 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LA1LE_1LF---_0LG0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LA_1RA1RE_1RF---_0RG0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19754_14 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LA1RE_1LF0LA_1RG0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LA_1RA1LE_1RF0RA_1LG0RC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
