(* SBC7_9897.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9897) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9897_00 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LB0LD_1LE0LB_1RF0LC_1RA0RF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9897_01 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LB0LD_1LE0LD_1RF0LC_1RA0RF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9897_02 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LB0RD_1RE1RA_0LA0LA_1LE1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9897_03 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LB0RD_1RE1RA_0LA0LF_1LE0LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9897_04 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LB0RD_1RE1RA_0LA0LF_1LE1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=- *)
Lemma sbc7_9897_05 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LB1LD_0LE---_1LA0LF_1LC0RA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_1RB1RD_0RE---_1RA0RF_1RC0LA_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=- *)
Lemma sbc7_9897_06 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LB1LD_0LE---_1LA0LF_1LC0RA_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_1RB1RD_0RE---_1RA0RF_1RC0LA_1LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=- *)
Lemma sbc7_9897_07 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LB1LD_0LE---_1LA0LF_1LC1RC_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_1RB1RD_0RE---_1RA0RF_1RC1LC_1LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_9897_08 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LB1LD_0LE---_1LA1LF_1LC1RB_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_1RB1RD_0RE---_1RA1RF_1RC1LB_0LF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_9897_09 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD---_0RE1LF_1LC1RD_0LG0RB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD---_0LE1RF_1RC1LD_0RG0LB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_9897_10 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RA_0LE0LA_0RA1LE_0RF0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_9897_11 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RA_0LE0LA_0RA1LE_0RG---_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_9897_12 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RA_1LE0LA_1RF1RD_0RF0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9897_13 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RE_0LD1LE_0LA1RB_1LE0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0LE_0RD1RE_0RA1LB_1RE0LC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9897_14 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RE_0LD1LE_0LA1RB_1LE0RC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0LE_0RD1RE_0RA1LB_1RE0LC_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
