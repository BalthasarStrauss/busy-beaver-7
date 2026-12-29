(* SBC7_5224.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5224) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_5224_00 : ~halts (TM_from_str "1RB0RC_1LA1LA_0LF1RD_1LE1RA_0LF0LE_1LB1LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RA_0RF1LD_1RE1LA_0RF0RE_1RB1RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5224_01 : ~halts (TM_from_str "1RB0RC_1LA1LA_1LC0RD_1LE1RA_1LF---_0LG0LE_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RA_1RC0LD_1RE1LA_1RF---_0RG0RE_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5224_02 : ~halts (TM_from_str "1RB0RC_1LA1LA_1LF1RD_1RE0RG_0RC---_0LG1LC_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RA_1RF1LD_1LE0LG_0LC---_0RG1RC_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5224_03 : ~halts (TM_from_str "1RB0RC_1LA1LA_1RF0LD_1LE0LA_0LC0RG_1RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5224_04 : ~halts (TM_from_str "1RB0RC_1LA1LA_1RF0LD_1LE0LD_0LC0RG_1RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5224_05 : ~halts (TM_from_str "1RB0RC_1LA1LA_1RF0LD_1LE1LA_0LC0RG_1RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5224_06 : ~halts (TM_from_str "1RB0RC_1LA1LA_1RF0LD_1LE1RE_0LC0RG_1RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5224_07 : ~halts (TM_from_str "1RB0RC_1LA1LA_1RF1RD_0LE---_1LF0LE_1RA0RG_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5224_08 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LD1LD_0RE0LG_1LG1RF_0RE0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0RD1RD_0LE0RG_1RG1LF_0LE0LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5224_09 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LD1RD_0RE0LF_1LF1RD_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0RD1LD_0LE0RF_1RF1LD_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5224_10 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LE1LD_1LE---_0RF0LG_1LG1RE_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0RE1RD_1RE---_0LF0RG_1RG1LE_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5224_11 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LE1LD_1RE---_0RG0LF_0LB0RD_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0RE1RD_1LE---_0LG0RF_0RB0LD_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5224_12 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LE1LD_1RE---_0RG0LF_0LB0RD_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0RE1RD_1LE---_0LG0RF_0RB0LD_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5224_13 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LF1LD_0RE---_1LG1RF_0RE0LG_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0RF1RD_0LE---_1RG1LF_0LE0RG_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5224_14 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LF1RD_0RE0LE_1LF1RB_1LG---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0RF1LD_0LE0RE_1RF1LB_1RG---_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.
