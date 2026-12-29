(* SBC7_3954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3954_00 : ~halts (TM_from_str "1RB0LF_1LC0LD_0LG0RD_0LA1RE_1LA1RB_1LB0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_0RG0LD_0RA1LE_1RA1LB_1RB0LD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3954_01 : ~halts (TM_from_str "1RB0LF_1LC0LD_0LG0RD_0LA1RE_1LA1RB_1LB1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_0RG0LD_0RA1LE_1RA1LB_1RB1LB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3954_02 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RF1RD_1RC1LE_1LG0LF_0RA0RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3954_03 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LA0LC_1RB1RE_0RF---_1LC1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1RA0RC_1LB1LE_0LF---_1RC1LG_0RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3954_04 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LA0RC_1LF0RE_1RC0LD_1LE1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1RA0LC_1RF0LE_1LC0RD_1RE1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3954_05 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LA1LB_1LC0LE_0RF1LC_1RG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1RA1RB_1RC0RE_0LF1RC_1LG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_3954_06 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RB0LB_1RG1LE_0RA0LA_0RD---_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1LB0RB_1LG1RE_0LA0RA_0LD---_0LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=001100 d1a=- *)
Lemma sbc7_3954_07 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RE1LA_1LD0LE_0LB0RF_0RG0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1LE1RA_1RD0RE_0RB0LF_0LG0LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [0;0;1;1;0;0] [0;0;1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3954_08 : ~halts (TM_from_str "1RB0LF_1LC0LE_0RC0LD_1LA0RF_1RD0RE_1RE0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3954_09 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LA0LD_1LA---_0RF1RE_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RE_1RA0RD_1RA---_0LF1LE_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3954_10 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LA0RD_0RA1RE_0RF1RD_0LC0LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3954_11 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LF0LD_1RA1LE_0LD1RC_---0RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3954_12 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LG0RD_1LB1RE_1LF0RA_0LD0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RE_1RG0LD_1RB1LE_1RF0LA_0RD0RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3954_13 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RD0LD_1LA0RG_0LA0RF_1LB---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RE_1LD0RD_1RA0LG_0RA0LF_1RB---_1LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3954_14 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RG0RD_---1LE_1RF1LF_0LG0RC_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RE_1LG0LD_---1RE_1LF1RF_0RG0LC_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
