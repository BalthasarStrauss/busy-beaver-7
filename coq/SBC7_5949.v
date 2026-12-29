(* SBC7_5949.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5949) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5949_00 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LE0LD_1LA1RF_1RC0LA_0RG---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5949_01 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LE1LD_0LE---_1RF0LB_0RG0RA_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RE1RD_0RE---_1LF0RB_0LG0LA_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_5949_02 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LF1LD_0RA0LG_1RC0RF_1RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RF1RD_0LA0RG_1LC0LF_1LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_5949_03 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LF1LD_0RB0LG_1RC0RF_1RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RF1RD_0LB0RG_1LC0LF_1LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5949_04 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LF1LD_1RB1LC_---1RA_0LG0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RF1RD_1LB1RC_---1LA_0RG0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5949_05 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LG0LD_1LA0LF_1LE1RA_1LD0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RG0RD_1RA0RF_1RE1LA_1RD0LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5949_06 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LG0LD_1LA0LF_1RA1RA_1LD0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RG0RD_1RA0RF_1LA1LA_1RD0LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5949_07 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RA0LD_0LB0LF_1RA---_1LD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LA0RD_0RB0RF_1LA---_1RD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5949_08 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RA0LD_0LB0LF_1RA---_1LD0LG_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LA0RD_0RB0RF_1LA---_1RD0RG_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5949_09 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RA0LD_0LB0LF_1RA0LD_1LD0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LA0RD_0RB0RF_1LA0RD_1RD0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_5949_10 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RA0LD_0LB0LF_1RA0RG_1LD1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LA0RD_0RB0RF_1LA0LG_1RD1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5949_11 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RA0LD_0LB0LF_1RA1RA_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LA0RD_0RB0RF_1LA1LA_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5949_12 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RA0LD_0LB0LF_1RA1RC_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LA0RD_0RB0RF_1LA1LC_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5949_13 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RA0LD_0LB0LF_1RA1RE_1LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LA0RD_0RB0RF_1LA1LE_1RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_5949_14 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RA0LD_0LB0LG_0LF1RC_1LA---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LA0RD_0RB0RG_0RF1LC_1RA---_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.
