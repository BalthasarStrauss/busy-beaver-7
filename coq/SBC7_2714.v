(* SBC7_2714.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2714) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_2714_00 : ~halts (TM_from_str "1RB0LD_1LC0LA_0RD0LB_1RB1RE_0RF---_1RG1RF_0RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_2714_01 : ~halts (TM_from_str "1RB0LD_1LC0LA_0RF0RA_1LE0RB_0LB1RC_0RD1RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2714_02 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LD0RC_0RE0LF_1LF1RC_1LG---_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_1RD0LC_0LE0RF_1RF1LC_1RG---_1LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2714_03 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LD1RC_0LE1LA_0LF0RF_1RG1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_1RD1LC_0RE1RA_0RF0LF_1LG1RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2714_04 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LD1RC_0LE1LA_1LF0RG_1RE---_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_1RD1LC_0RE1RA_1RF0LG_1LE---_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2714_05 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LE1RB_1LB---_1LF0RG_1RE0LD_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_1RE1LB_1RB---_1RF0LG_1LE0RD_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_2714_06 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LF1RA_1RG0LE_1LB---_1LD0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_1RF1LA_1LG0RE_1RB---_1RD0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2714_07 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LG1RB_0LE1LF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_1RG1LB_0RE1RF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2714_08 : ~halts (TM_from_str "1RB0LD_1LC0LB_1RF0RD_0RF1LE_0LB---_0LA0RG_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2714_09 : ~halts (TM_from_str "1RB0LD_1LC0LD_---0LD_1RE1LB_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2714_10 : ~halts (TM_from_str "1RB0LD_1LC0LD_---1RD_1RE1LB_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2714_11 : ~halts (TM_from_str "1RB0LD_1LC0LD_0LE0RA_0RB0RF_1RA0LA_1RG---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2714_12 : ~halts (TM_from_str "1RB0LD_1LC0LD_1RF0LD_1LE0RC_1LC0LG_1LA0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RD_1LF0RD_1RE0LC_1RC0RG_1RA0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2714_13 : ~halts (TM_from_str "1RB0LD_1LC0LD_1RF0RD_1LF1RE_1RC---_0LG0RF_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_2714_14 : ~halts (TM_from_str "1RB0LD_1LC0LE_0LF0LD_1LE0RF_0LB1LA_1RC0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RE_0RF0RD_1RE0LF_0RB1RA_1LC0LG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1] [0;0;1] 15000%N. Qed.
