(* SBC7_3268.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3268) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_3268_00 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0RB_1RE0RF_0LF0LB_0LG1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_3268_01 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0RB_1RE1RA_0LF0LB_0LG1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110000 d1=110100 d1a=1101 *)
Lemma sbc7_3268_02 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD1LF_1LA1RG_0RF1LA_0LA0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3268_03 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD1RG_1LA---_1RF1LA_1RC0RF_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_3268_04 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD1RG_1LA1LE_1LF---_0RC1LG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD1LG_1RA1RE_1RF---_0LC1RG_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3268_05 : ~halts (TM_from_str "1RB0LE_0RC0LC_0RD0LF_1LE0RG_1LA---_1RB1LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_0LD0RF_1RE0LG_1RA---_1LB1RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3268_06 : ~halts (TM_from_str "1RB0LE_0RC0LC_0RD0LF_1LE0RG_1LA---_1RB1LD_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_0LD0RF_1RE0LG_1RA---_1LB1RD_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3268_07 : ~halts (TM_from_str "1RB0LE_0RC0LC_0RD0LF_1LE0RG_1LA---_1RB1LD_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_0LD0RF_1RE0LG_1RA---_1LB1RD_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3268_08 : ~halts (TM_from_str "1RB0LE_0RC0LC_0RD0LF_1LE0RG_1LA---_1RB1LD_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_0LD0RF_1RE0LG_1RA---_1LB1RD_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3268_09 : ~halts (TM_from_str "1RB0LE_0RC0LC_0RD1RG_1RE0LA_0LF1RB_1RC1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_3268_10 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LB1RD_0RE0RC_1LF0RA_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1RB1LD_0LE0LC_1RF0LA_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_3268_11 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LC1RD_0RE0RC_1LF0RA_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1RC1LD_0LE0LC_1RF0LA_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_3268_12 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD0RF_1LA---_1LF1LD_1LG0RA_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1RD0LF_1RA---_1RF1RD_1RG0LA_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3268_13 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RA_0LA0RG_0RF1LE_0LB1RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3268_14 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RA_0LA0RG_0RF1LE_1LD1RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
