(* SBC7_5511.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5511) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5511_00 : ~halts (TM_from_str "1RB0RD_0LC0LE_1RB0RD_1RE---_1LF0RA_0LG0LF_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RE_1LB0LD_1LE---_1RF0LA_0RG0RF_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5511_01 : ~halts (TM_from_str "1RB0RD_0LC0LE_1RF1LD_1LE1RF_0LC1RG_0RD1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RE_1LF1RD_1RE1LF_0RC1LG_0LD1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_5511_02 : ~halts (TM_from_str "1RB0RD_0LC0LF_0LE0LD_1LE0LG_1RF1LB_0RA0RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RF_0RE0RD_1RE0RG_1LF1RB_0LA0LE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5511_03 : ~halts (TM_from_str "1RB0RD_0LC0LF_0RE1LD_1LB0RE_1LF0RE_1RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RF_0LE1RD_1RB0LE_1RF0LE_1LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5511_04 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LA0RD_0RE0LE_1LC1RF_0RC1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5511_05 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LA0RD_0RE0LE_1LC1RG_---1RD_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5511_06 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LA0RD_0RE0LG_1LC1RF_0RC1RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5511_07 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LD1LB_0RE0RG_1RA1RE_1LA1LB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5511_08 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LD1LB_0RE0RG_1RA1RE_1LA1RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5511_09 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LE0RD_1RC1RD_0RA1LF_1LB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RF_1RE0LD_1LC1LD_0LA1RF_1RB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5511_10 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LE0RD_1RC1RD_1RA1LF_1LB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RF_1RE0LD_1LC1LD_1LA1RF_1RB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5511_11 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LG1RD_1LE---_0RF0RE_1RG0LB_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RF_1RG1LD_1RE---_0LF0LE_1LG0RB_1RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;1;0;0;0;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5511_12 : ~halts (TM_from_str "1RB0RD_0LC0LF_1RD1LB_0RE1LG_1LB1RC_0RA0LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5511_13 : ~halts (TM_from_str "1RB0RD_0LC0LF_1RD1LB_0RE1LG_1LB1RC_0RA0LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5511_14 : ~halts (TM_from_str "1RB0RD_0LC0LF_1RD1LB_0RE1LG_1LB1RC_0RA0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
