(* SBC7_9661.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9661) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_9661_00 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0RG_1LD1RE_1RB0LA_0LA1LB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9661_01 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0RG_1LE1RC_0LA0RE_0LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0LG_1RE1LC_0RA0LE_0RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9661_02 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1LF_1LE1RC_0LA---_0LG0RD_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD1RF_1RE1LC_0RA---_0RG0LD_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9661_03 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1LG_1RE0LG_0LA1RE_1LC0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD1RG_1LE0RG_0RA1LE_1RC0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9661_04 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1RE_1LE1RC_0LA---_0LG0RD_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD1LE_1RE1LC_0RA---_0RG0LD_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_9661_05 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD1RG_1LD1RE_1RB0LA_0LA1LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9661_06 : ~halts (TM_from_str "1RB1LF_0LB1RC_1LD0RD_0LA1RE_0RC0LD_0LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_1RD0LD_0RA1LE_0LC0RD_0RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9661_07 : ~halts (TM_from_str "1RB1LF_0LB1RC_1LD0RD_0LA1RE_0RC0LD_0LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_1RD0LD_0RA1LE_0LC0RD_0RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9661_08 : ~halts (TM_from_str "1RB1LF_0LB1RC_1LD0RD_0LA1RE_0RC0LD_0LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_1RD0LD_0RA1LE_0LC0RD_0RE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9661_09 : ~halts (TM_from_str "1RB1LF_0LC---_---1RD_0RE0LE_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9661_10 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE---_0RF0LG_1LB0RC_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE---_0LF0RG_1RB0LC_0RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9661_11 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE---_1LC0RC_0LG0LD_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE---_1RC0LC_0RG0RD_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9661_12 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE---_1LC0RC_0LG1LC_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE---_1RC0LC_0RG1RC_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9661_13 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LB_0RF0LG_1LB0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RB_0LF0RG_1RB0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9661_14 : ~halts (TM_from_str "1RB1LF_0LC---_0LA1RD_0RE0LB_1LC0RC_1LG0LD_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0RA1LD_0LE0RB_1RC0LC_1RG0RD_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
