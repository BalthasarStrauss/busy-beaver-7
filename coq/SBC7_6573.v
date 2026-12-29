(* SBC7_6573.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6573) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6573_00 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RC_0LE1RA_1RF0LB_0RC---_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6573_01 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_0LE---_1RB0LB_1LF1RA_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6573_02 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_0LE1RA_1RB0LB_1LD---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6573_03 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RG_0LE---_0RG1LF_0LB0RA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LG_0RE---_0LG1RF_0RB0LA_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6573_04 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RG_0LE---_0RG1LF_0LB0RA_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LG_0RE---_0LG1RF_0RB0LA_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6573_05 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RG_0LE---_0RG1LF_0LB0RA_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LG_0RE---_0LG1RF_0RB0LA_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6573_06 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RG_0LE---_0RG1LF_0LB0RC_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LG_0RE---_0LG1RF_0RB0LC_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6573_07 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RA_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LA_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6573_08 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0RA_0LE0RF_0LG1LF_1LE---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0LA_0RE0LF_0RG1RF_1RE---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100000 d1=101010 d1a=10101 *)
Lemma sbc7_6573_09 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0RA_1LE0RB_1LF0LD_0LA0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100000 d1=101010 d1a=10101 *)
Lemma sbc7_6573_10 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0RA_1LE0RB_1LF0LD_0LA1RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_6573_11 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD1RC_1LE0RB_1LA0LF_1LE0LA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6573_12 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD1RG_0RE1LF_1LA---_0LA0RB_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6573_13 : ~halts (TM_from_str "1RB0RG_0RC0LE_0LC0RD_1LA---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6573_14 : ~halts (TM_from_str "1RB0RG_0RC0LE_0LC0RD_1LE---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
