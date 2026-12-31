(* SBC7_11305.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11305) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11305_00 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RA_0LE1RF_1LB0LB_---0RG_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11305_01 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RA_0LE1RF_1RB0LB_---0LG_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11305_02 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RA_0LE1RG_1RF0LB_0RC0RF_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11305_03 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RF_0LE1RA_1RB0LB_0RG---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11305_04 : ~halts (TM_from_str "1RB1RD_0RC1LD_1RD---_0LE0LB_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11305_05 : ~halts (TM_from_str "1RB1RD_0RC1LD_1RD---_1LE0RF_1RG1LA_0RG0LD_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_11305_06 : ~halts (TM_from_str "1RB1RD_0RC1LD_1RD0LD_0LE0RA_1LG0LF_0RD---_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RD_1LD0RD_0RE0LA_1RG0RF_0LD---_1LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_11305_07 : ~halts (TM_from_str "1RB1RD_0RC1LD_1RD0LD_0LE0RA_1LG0LF_1LG---_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RD_1LD0RD_0RE0LA_1RG0RF_1RG---_1LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11305_08 : ~halts (TM_from_str "1RB1RD_0RC1LD_1RD0LG_1LE0RE_1RC0LF_0LA1LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11305_09 : ~halts (TM_from_str "1RB1RD_0RC1LE_0LD1RF_1LA1LB_0LF0LA_0RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RE_0RD1LF_1RA1RB_0RF0RA_0LG0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11305_10 : ~halts (TM_from_str "1RB1RD_0RC1LE_0LD1RF_1LA1LB_0LF0LG_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RE_0RD1LF_1RA1RB_0RF0RG_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11305_11 : ~halts (TM_from_str "1RB1RD_0RC1LE_0LD1RF_1LA1LB_0LF0LG_0RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RE_0RD1LF_1RA1RB_0RF0RG_0LG0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11305_12 : ~halts (TM_from_str "1RB1RD_0RC1LE_0LD1RG_1LB---_0LF0LA_0RF0LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RE_0RD1LG_1RB---_0RF0RA_0LF0RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11305_13 : ~halts (TM_from_str "1RB1RD_0RC1LE_0RD0RB_1LA0LG_---0LF_1RA0LA_0RF1LA") c0.
Proof. solve_sbc7b_vm 25000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_11305_14 : ~halts (TM_from_str "1RB1RD_0RC1LE_0RD0RG_1LE1RA_0LF1RF_0LA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.
