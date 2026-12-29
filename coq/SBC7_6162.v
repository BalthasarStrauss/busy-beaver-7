(* SBC7_6162.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6162) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6162_00 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE1RD_1LE---_1RF0LB_0RA0LB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6162_01 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RD0LD_1LE---_0LF1LE_1RF1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6162_02 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RD1LB_1RE1LA_1LG0LA_1RC0RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6162_03 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE0LD_1LB0LE_0RA1RG_1LG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6162_04 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE0LD_1LB0LE_0RA1RG_1RG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6162_05 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE0LD_1LB0LG_0RA1RG_1LG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6162_06 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE0LD_1LB0RA_0RA1RG_1LG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6162_07 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE0LD_1LB1RB_0RA1RG_1LG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6162_08 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE1LD_1LB1LC_0RD0LA_1RE0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1LE1RD_1RB1RC_0LD0RA_1LE0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6162_09 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE1LD_1LB1LF_0RD0LA_1RE---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1LE1RD_1RB1RF_0LD0RA_1LE---_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6162_10 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE1LD_1LB1LF_0RD0LA_1RE---_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1LE1RD_1RB1RF_0LD0RA_1LE---_0RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6162_11 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE1LD_1LB1RE_0RD0LA_0RB0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1LE1RD_1RB1LE_0LD0RA_0LB0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6162_12 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE1LD_1LB1RE_0RD0LA_1LE0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1LE1RD_1RB1LE_0LD0RA_1RE0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6162_13 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE1LD_1LB1RE_0RD0LA_1RE0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1LE1RD_1RB1LE_0LD0RA_1LE0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6162_14 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RF0RD_0LE1RG_1LB---_0RD1LB_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
