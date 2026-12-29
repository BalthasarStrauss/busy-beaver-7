(* SBC7_1818.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1818) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1818_00 : ~halts (TM_from_str "1RB0LC_0LC0RB_1LD0RD_1RE0LF_1LA1RB_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LB_1RD0LD_1LE0RF_1RA1LB_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1818_01 : ~halts (TM_from_str "1RB0LC_0LC0RB_1LD0RD_1RE0LF_1LA1RB_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LB_1RD0LD_1LE0RF_1RA1LB_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1818_02 : ~halts (TM_from_str "1RB0LC_0LC0RC_0RE1RD_1RE0RG_1LF0LB_1LA0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1818_03 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LC1LD_1LE0LA_0LF0RG_0RA---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1RC1RD_1RE0RA_0RF0LG_0LA---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1818_04 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LF0RD_0RE1LG_0LF1LA_1LA0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1RF0LD_0LE1RG_0RF1RA_1RA0RD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1818_05 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LF1RD_0RE1LF_1LA0RG_0LD0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1818_06 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LG1RD_0LD0RE_0RF---_0LG1LA_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1RG1LD_0RD0LE_0LF---_0RG1RA_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1818_07 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LG1RD_0LD0RE_0RF---_0LG1LA_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1RG1LD_0RD0LE_0LF---_0RG1RA_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_1818_08 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LG1RD_0LD0RE_0RF---_1LC1LA_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1RG1LD_0RD0LE_0LF---_1RC1RA_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_1818_09 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LG1RD_0LD0RE_1RF---_0RB0RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1RG1LD_0RD0LE_1LF---_0LB0LC_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1818_10 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LG1RD_0LD0RE_1RF---_1LG0RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1RG1LD_0RD0LE_1LF---_1RG0LC_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1818_11 : ~halts (TM_from_str "1RB0LC_0LC0RC_1RE0LD_1LC1LA_1RG0RF_0RG---_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1818_12 : ~halts (TM_from_str "1RB0LC_0LC0RC_1RE1LD_0LE0LG_1RF0LB_1LA0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1LE1RD_0RE0RG_1LF0RB_1RA0RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1818_13 : ~halts (TM_from_str "1RB0LC_0LC0RC_1RE1LD_0LE1LG_1RF0LB_1LA0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1LE1RD_0RE1RG_1LF0RB_1RA0RB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1818_14 : ~halts (TM_from_str "1RB0LC_0LC0RC_1RE1LD_0LE1LG_1RF0LB_1LA0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1LE1RD_0RE1RG_1LF0RB_1RA0RB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
