(* SBC7_6181.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6181) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6181_00 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD1RA_0LE0RG_0LA1LF_1LD---_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6181_01 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD---_1RE1LF_1LD0LG_1LG1RB_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD---_1LE1RF_1RD0RG_1RG1LB_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6181_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0LG_1LE0LB_1RB1LC_0LB---_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD0RG_1RE0RB_1LB1RC_0RB---_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6181_03 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0LG_1LE0LB_1RF1LC_0LD0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD0RG_1RE0RB_1LF1RC_0RD0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6181_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1LC_1RE1RD_1RF0LC_0LG1RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6181_05 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1LC_1RE1RD_1RF0LC_1LG1RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6181_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1LC_1RE1RD_1RF0LG_0LE1RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6181_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1RD_0LE---_1RF0LF_0RG1LB_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=110111 d1a=- *)
Lemma sbc7_6181_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1RG_0LE0LG_1LA1RF_1LC---_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_6181_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1RG_0LE0LG_1LB1RF_1LC---_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=110111 d1a=11 *)
Lemma sbc7_6181_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1RG_0LE0LG_1RG1RF_1LC---_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6181_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_0RD0LD_1LE1RB_1RA1LG_1RD---_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6181_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_0RD1RD_0LE---_1RF0LF_0RG1LB_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_6181_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_0RD1RG_1LE---_1LF0RB_1LB0LD_1LB1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6181_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LC0LD_1LE1RB_1RA1LG_1RD---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
