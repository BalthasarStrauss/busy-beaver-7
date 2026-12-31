(* SBC7_10398.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10398) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10398_00 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LE0LD_1LB0LC_1RC1RF_0LA0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0RE0RD_1RB0RC_1LC1LF_0RA0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_10398_01 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RE0RD_0RG0LB_1RA0LF_1LD---_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10398_02 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LA0RD_1RE0LC_0RF0LD_0LC1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_1RA0LD_1LE0RC_0LF0RD_0RC1LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10398_03 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LD0LC_1LA1RA_1LF1RE_0LC0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_1RD0RC_1RA1LA_1RF1LE_0RC0LD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10398_04 : ~halts (TM_from_str "1RB1LG_1LC1LE_1RE0LD_1LA0RC_0RF0LC_0LD1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_1LE0RD_1RA0LC_0LF0RC_0RD1LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10398_05 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD0LB_0LE---_1RA0LG_0LE1RA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD0RB_0RE---_1LA0RG_0RE1LA_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10398_06 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD1LC_0LE0LB_1LA1RF_1RE1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD1RC_0RE0RB_1RA1LF_1LE1LA_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10398_07 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD1RC_1LA0RE_1RF0LD_0RC0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD1LC_1RA0LE_1LF0RD_0LC0RE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_10398_08 : ~halts (TM_from_str "1RB1LG_1LC1LF_0RD1RC_1RE0RF_1RF0LB_0LA0RE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10398_09 : ~halts (TM_from_str "1RB1LG_1LC1RA_---0LD_1LA1LE_0LG0LF_1RB0LC_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_---0RD_1RA1RE_0RG0RF_1LB0RC_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10398_10 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LA0LD_1LA1LE_1LC0LF_1RB0LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0RA0RD_1RA1RE_1RC0RF_1LB0RC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10398_11 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LA0LD_1LA1LE_1LC0LF_1RE0LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0RA0RD_1RA1RE_1RC0RF_1LE0RC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10398_12 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LA0LD_1LE1LF_1RB0LC_1LC0LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0RA0RD_1RE1RF_1LB0RC_1RC0RE_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10398_13 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LA1LD_1RE---_1LA0RF_1RG1RE_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0RA1RD_1LE---_1RA0LF_1LG1LE_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10398_14 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0LD_1LA1LE_1LB0LF_0RE0LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0RD_1RA1RE_1RB0RF_0LE0RC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
