(* SBC7_5185.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5185) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5185_00 : ~halts (TM_from_str "1RB0RC_0RC0RG_0LD1RF_1LE0RB_0LA1LC_0RD0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_5185_01 : ~halts (TM_from_str "1RB0RC_0RC0RG_0RD1LD_1LE---_0LF0RE_1LA0LF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_0LD1RD_1RE---_0RF0LE_1RA0RF_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_5185_02 : ~halts (TM_from_str "1RB0RC_0RC0RG_0RD1LD_1LE---_0LF0RE_1LA0LF_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_0LD1RD_1RE---_0RF0LE_1RA0RF_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5185_03 : ~halts (TM_from_str "1RB0RC_0RC0RG_0RD1RA_1LD1LE_0LF0LA_1LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_0LD1LA_1RD1RE_0RF0RA_1RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_5185_04 : ~halts (TM_from_str "1RB0RC_0RC0RG_1LB1LD_0LE---_1LF1LE_1LA0LC_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_1RB1RD_0RE---_1RF1RE_1RA0RC_0RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5185_05 : ~halts (TM_from_str "1RB0RC_0RC0RG_1LD---_0LE0RA_1LF0RC_1RD0LE_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5185_06 : ~halts (TM_from_str "1RB0RC_0RC0RG_1LD---_0LE0RA_1LF1RE_1RD0LE_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_5185_07 : ~halts (TM_from_str "1RB0RC_0RC0RG_1LD1LE_1LA0LC_0LF---_0LC0RA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_1RD1RE_1RA0RC_0RF---_0RC0LA_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_5185_08 : ~halts (TM_from_str "1RB0RC_0RC0RG_1LD1LE_1LA0LC_0LF---_0LC0RA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_1RD1RE_1RA0RC_0RF---_0RC0LA_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_5185_09 : ~halts (TM_from_str "1RB0RC_0RC0RG_1RD0LD_1LE1RB_1LC0LF_1RE0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_5185_10 : ~halts (TM_from_str "1RB0RC_0RC0RG_1RD1LF_0LE0RG_1LA1LE_0LD---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_1LD1RF_0RE0LG_1RA1RE_0RD---_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5185_11 : ~halts (TM_from_str "1RB0RC_0RC1LA_0LD1LD_0RE0LF_1LF1RB_0LG---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_0RD1RD_0LE0RF_1RF1LB_0RG---_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5185_12 : ~halts (TM_from_str "1RB0RC_0RC1LA_0LD1RB_0RE0LF_1LD1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_0RD1LB_0LE0RF_1RD1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5185_13 : ~halts (TM_from_str "1RB0RC_0RC1LA_0LD1RB_0RE0LF_1LF---_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_0RD1LB_0LE0RF_1RF---_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5185_14 : ~halts (TM_from_str "1RB0RC_0RC1LA_0LD1RB_0RE0LF_1LF1LA_0LG---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RA_0RD1LB_0LE0RF_1RF1RA_0RG---_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
