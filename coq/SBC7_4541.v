(* SBC7_4541.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4541) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4541_00 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD1LF_1RE1RE_1RF---_1LG0RB_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4541_01 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD1RC_1LE---_1RB1LF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_1LD1LC_1RE---_1LB1RF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4541_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0LD_1RF1LE_0LA1LD_1RA1RG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_4541_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RB_0RA1LE_1LF1RB_1LC0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_4541_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RC_1RE1LE_0RA0LF_1LC1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4541_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RD_---1LE_1LA0LB_1LG0RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0LD_---1RE_1RA0RB_1RG0LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_4541_06 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RD_---1LE_1LA1LE_1RA0RG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0LD_---1RE_1RA1RE_1LA0LG_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4541_07 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RE_1LC0RC_1LA0LE_0RB0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4541_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD---_0RE0RA_1LA0RG_1RE0LG_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4541_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD---_0RE0RA_1LA1RB_1RE0LG_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4541_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD1LG_1LE1RB_0LB1RA_0LD0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4541_11 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD1RC_1LE---_1LE1LF_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD1LC_1RE---_1RE1RF_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_4541_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD1RF_0LE---_1RF1LF_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4541_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LC1LD_1LA1LE_0RC---_0RA0LF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RC1RD_1RA1RE_0LC---_0LA0RF_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4541_14 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LC1LD_1LA1LE_0RC---_0RA1RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RC1RD_1RA1RE_0LC---_0LA1LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
