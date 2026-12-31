(* SBC7_10869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10869_00 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10869_01 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10869_02 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10869_03 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_10869_04 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RE1LD_0LB1LG_1RF---_0RA1RB_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_10869_05 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RF1LD_1RE0LB_1RA0RB_0RE1LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_10869_06 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RF1RD_1RE---_0LB0LD_0RG1LE_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10869_07 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RG1LD_0LE---_1LF0RF_0RA0LF_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10869_08 : ~halts (TM_from_str "1RB1RC_0LC0LG_0LF1RD_0RE0LB_1LC0RC_0RG1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RG_0RF1LD_0LE0RB_1RC0LC_0LG1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10869_09 : ~halts (TM_from_str "1RB1RC_0LC0LG_0LF1RD_0RE0LB_1LC0RC_1RD1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RG_0RF1LD_0LE0RB_1RC0LC_1LD1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10869_10 : ~halts (TM_from_str "1RB1RC_0LC0LG_0RA0RD_1RE0RA_0LF---_1RA1LB_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10869_11 : ~halts (TM_from_str "1RB1RC_0LC0LG_0RD0RD_1RE0RA_1LF0LA_1LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RG_0LD0LD_1LE0LA_1RF0RA_1RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10869_12 : ~halts (TM_from_str "1RB1RC_0LC0LG_0RD0RD_1RE0RA_1LF1LA_1LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RG_0LD0LD_1LE0LA_1RF1RA_1RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10869_13 : ~halts (TM_from_str "1RB1RC_0LC0LG_1LE0RD_1RC0RA_1LF1LC_1RC0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RG_1RE0LD_1LC0LA_1RF1RC_1LC0RB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10869_14 : ~halts (TM_from_str "1RB1RC_0LC0LG_1LE0RD_1RC0RA_1LF1LC_1RC0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0RG_1RE0LD_1LC0LA_1RF1RC_1LC0RB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
