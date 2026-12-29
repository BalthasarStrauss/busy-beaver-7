(* SBC7_6779.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6779) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6779_00 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE1LD_1LC0LC_1LF0RG_0RE---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE1RD_1RC0RC_1RF0LG_0LE---_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6779_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE1LD_1LC0LC_1LF0RG_0RE---_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE1RD_1RC0RC_1RF0LG_0LE---_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6779_02 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE1LD_1LC0LC_1LF0RG_0RE---_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE1RD_1RC0RC_1RF0LG_0LE---_1RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6779_03 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE1LD_1LC0LC_1LF1LF_0RA---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE1RD_1RC0RC_1RF1RF_0LA---_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6779_04 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE1LD_1LC0LC_1LF1LF_0RA---_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE1RD_1RC0RC_1RF1RF_0LA---_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6779_05 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE1LD_1LC0LC_1LF1LF_0RA---_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE1RD_1RC0RC_1RF1RF_0LA---_1RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6779_06 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE1RD_0LA0RB_1LD1LF_0LE1LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE1LD_0RA0LB_1RD1RF_0RE1RA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6779_07 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LG1LD_0LE0LC_1RD1LF_1RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RG1RD_0RE0RC_1LD1RF_1LA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6779_08 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RA1LD_0LE0LC_0LF0LG_0LB0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LA1RD_0RE0RC_0RF0RG_0RB0RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6779_09 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LB_1LA0RE_1RF1RF_1RA1RD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6779_10 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LD_0LB0RE_1RF---_0RG1LA_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6779_11 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LD_0LB0RE_1RF---_1LA0RG_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6779_12 : ~halts (TM_from_str "1RB0RG_1LC1RC_---1LD_0LE0RA_1LF0RA_1LG0RG_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LC_---1RD_0RE0LA_1RF0LA_1RG0LG_1LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6779_13 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LA0LD_1RE0LD_0LF0RA_1RA1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_6779_14 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LE0LD_1RE0LB_1RF0LF_1RA0RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
