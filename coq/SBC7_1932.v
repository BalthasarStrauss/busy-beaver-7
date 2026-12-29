(* SBC7_1932.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1932) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1932_00 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_0LE0RE_1LA0LF_1LC1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD0LA_0RE0LE_1RA0RF_1RC1LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1932_01 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_0LE1LF_1RA1LF_0RA1RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_1932_02 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_0LE1RG_1LF1LE_0RC1RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1932_03 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_1LE---_1RG0LF_0LB0RE_0LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1932_04 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_1LE0LD_1RF0LC_---1RA_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1932_05 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_1LE0LD_1RF0LC_---1RA_1RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1932_06 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_1LE1LE_0LF0RA_1RF1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1932_07 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RE_1LE0RA_1RF0LC_0LD0RD_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010101 d1a=- *)
Lemma sbc7_1932_08 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RF_1LE---_0LA0LD_1RB1LB_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD0LF_1RE---_0RA0RD_1LB1RB_1LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_1932_09 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LA_1LE---_1LF1RE_1LA0RG_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD1RA_1RE---_1RF1LE_1RA0LG_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_1932_10 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LA_1LE---_1LF1RE_1LA0RG_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD1RA_1RE---_1RF1LE_1RA0LG_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1932_11 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LA_1LE---_1LF1RE_1LA1LA_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD1RA_1RE---_1RF1LE_1RA1RA_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1932_12 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LA_1LE---_1LF1RE_1LA1LA_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD1RA_1RE---_1RF1LE_1RA1RA_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_1932_13 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LE_1RD1LC_0LG0LF_0LC---_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD1RE_1LD1RC_0RG0RF_0RC---_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1932_14 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1RE_0LE---_0RF0LB_0LA0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
