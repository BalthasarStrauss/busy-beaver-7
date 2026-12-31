(* SBC7_10362.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10362) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10362_00 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RA0LD_1RE0LF_0LE1RA_1LD1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10362_01 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RA0LD_1RE0LF_1RB0RG_1LD1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10362_02 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RA0LD_1RE0LF_1RB1RA_1LD1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10362_03 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RA0LD_1RE0LF_1RB1RA_1LD1RC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10362_04 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RA1LD_0LE1LF_1RF0LG_0RB---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_0LA1RD_0RE1RF_1LF0RG_0LB---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10362_05 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RA1LD_0LE1LF_1RF0LG_0RB---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_0LA1RD_0RE1RF_1LF0RG_0LB---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10362_06 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RB0LB_1RE---_0LF1RC_1LA1RF_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_0LB0RB_1LE---_0RF1LC_1RA1LF_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10362_07 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RD0LD_1RE1LF_0RF0LB_0LA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_0LD0RD_1LE1RF_0LF0RB_0RA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_10362_08 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LC_1RE1RF_---0RF_1RB0LG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RC_1LE1LF_---0LF_1LB0RG_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10362_09 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LB_1RC0RE_0LC0LF_0RA---_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RB_1LC0LE_0RC0RF_0LA---_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10362_10 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LB_1RC0RE_0LC0LF_0RA---_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RB_1LC0LE_0RC0RF_0LA---_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10362_11 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LC_0RE1RB_0LF1LC_1RB---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RC_0LE1LB_0RF1RC_1LB---_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10362_12 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LC_0RE1RB_1LF1LC_1LD---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RC_0LE1LB_1RF1RC_1RD---_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10362_13 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LC_1LE1RB_0LE1RF_0RB---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RC_1RE1LB_0RE1LF_0LB---_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10362_14 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LC_1RE1LD_1LA0LF_---0RA_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RC_1LE1RD_1RA0RF_---0LA_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.
