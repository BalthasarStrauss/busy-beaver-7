(* SBC7_10671.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10671) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10671_00 : ~halts (TM_from_str "1RB1RB_1LA1LC_0LE0LD_0RE---_0RF0LG_1LG1RE_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA1RC_0RE0RD_0LE---_0LF0RG_1RG1LE_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10671_01 : ~halts (TM_from_str "1RB1RB_1LA1LC_0LE1LD_1LE---_0RF0LG_1LG1RE_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA1RC_0RE1RD_1RE---_0LF0RG_1RG1LE_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10671_02 : ~halts (TM_from_str "1RB1RB_1LA1LC_0LE1LD_1RE---_0RG0LF_0LB0RD_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA1RC_0RE1RD_1LE---_0LG0RF_0RB0LD_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10671_03 : ~halts (TM_from_str "1RB1RB_1LA1LC_0LE1LD_1RE---_0RG0LF_0LB0RD_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA1RC_0RE1RD_1LE---_0LG0RF_0RB0LD_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10671_04 : ~halts (TM_from_str "1RB1RB_1LA1LC_0LF0LD_0RE0LB_1RF---_1LB0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA1RC_0RF0RD_0LE0RB_1LF---_1RB0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10671_05 : ~halts (TM_from_str "1RB1RB_1LA1LC_1LF1RD_0RE1LE_0RC0RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA1RC_1RF1LD_0LE1RE_0LC0LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10671_06 : ~halts (TM_from_str "1RB1RB_1LA1LC_1LF1RD_0RE1LE_0RC0RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA1RC_1RF1LD_0LE1RE_0LC0LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10671_07 : ~halts (TM_from_str "1RB1RB_1LA1LC_1LF1RD_0RE1LE_1LD0RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA1RC_1RF1LD_0LE1RE_1RD0LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10671_08 : ~halts (TM_from_str "1RB1RB_1LA1LC_1LG1LD_1RE---_0RC0LF_0LG0RD_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA1RC_1RG1RD_1LE---_0LC0RF_0RG0LD_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10671_09 : ~halts (TM_from_str "1RB1RB_1LA1RC_0LC0RD_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10671_10 : ~halts (TM_from_str "1RB1RB_1LB0LC_0LD1RB_1LE0RE_0RF0LG_1RD1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB0RC_0RD1LB_1RE0LE_0LF0RG_1LD1RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10671_11 : ~halts (TM_from_str "1RB1RB_1LB0LC_0LD1RB_1LE0RE_0RF0LG_1RD1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB0RC_0RD1LB_1RE0LE_0LF0RG_1LD1RF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10671_12 : ~halts (TM_from_str "1RB1RB_1LB0LC_0LD1RG_1LE0RE_0RF0LG_1RD1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB0RC_0RD1LG_1RE0LE_0LF0RG_1LD1RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10671_13 : ~halts (TM_from_str "1RB1RB_1LB0LC_1LD0LE_1LE0RE_0LF0RG_1RG0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB0RC_1RD0RE_1RE0LE_0RF0LG_1LG0RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10671_14 : ~halts (TM_from_str "1RB1RB_1LB0LC_1LD1RF_1RE0LA_1RC0RE_0RB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
