(* SBC7_2257.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2257) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_2257_00 : ~halts (TM_from_str "1RB0LC_1LC0RC_0RE0LD_0LB0LD_1RG1RF_1RC---_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101000 d1=101001 d1a=- *)
Lemma sbc7_2257_01 : ~halts (TM_from_str "1RB0LC_1LC0RC_0RF0LD_0LE---_1LA1RB_1RG1RD_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2257_02 : ~halts (TM_from_str "1RB0LC_1LC0RC_1LE1LD_1LA0LA_0RF---_0RG1RF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1RE1RD_1RA0RA_0LF---_0LG1LF_1RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2257_03 : ~halts (TM_from_str "1RB0LC_1LC0RC_1LE1RD_0RF1RC_0LD0RA_1LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2257_04 : ~halts (TM_from_str "1RB0LC_1LC0RC_1LF1RD_1LD0RE_1LC1RB_0RF1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1RF1LD_1RD0LE_1RC1LB_0LF1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2257_05 : ~halts (TM_from_str "1RB0LC_1LC0RC_1LF1RD_1LD0RE_1LC1RB_1LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1RF1LD_1RD0LE_1RC1LB_1RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_2257_06 : ~halts (TM_from_str "1RB0LC_1LC0RC_1LG0RD_0RF1LE_1RC---_0LG1LA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1RG0LD_0LF1RE_1LC---_0RG1RA_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_2257_07 : ~halts (TM_from_str "1RB0LC_1LC0RC_1LG1RD_0LD0RE_0RF---_0LG1LA_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1RG1LD_0RD0LE_0LF---_0RG1RA_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_2257_08 : ~halts (TM_from_str "1RB0LC_1LC0RC_1LG1RD_0LD0RE_0RF---_1LC1LA_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1RG1LD_0RD0LE_0LF---_1RC1RA_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2257_09 : ~halts (TM_from_str "1RB0LC_1LC0RC_1LG1RD_0LD0RE_1RF---_1LG0RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1RG1LD_0RD0LE_1LF---_1RG0LC_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2257_10 : ~halts (TM_from_str "1RB0LC_1LC0RC_1LG1RD_0RB0LE_1LB0LF_1LG---_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1RG1LD_0LB0RE_1RB0RF_1RG---_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_2257_11 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RE0LD_1LC1LA_1RG0RF_0RG---_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2257_12 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RE0RD_0RG1LE_0LF0RA_1LA1LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1LE0LD_0LG1RE_0RF0LA_1RA1RF_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2257_13 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RE0RD_1RB1LE_0LF0RG_1LA1LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1LE0LD_1LB1RE_0RF0LG_1RA1RF_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2257_14 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RE0RD_1RB1LE_0LF1RG_1LA1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LC_1LE0LD_1LB1RE_0RF1LG_1RA1RF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
