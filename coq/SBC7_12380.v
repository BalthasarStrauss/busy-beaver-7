(* SBC7_12380.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12380) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=00 d1a=01 *)
Lemma sbc7_12380_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LB0LD_1RE0LB_0RF1RF_1RA0RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12380_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LB_1LE0LC_0LF1RD_0RA0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD0RB_1RE0RC_0RF1LD_0LA0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12380_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LB_1LE0LC_0LF1RD_1RE0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD0RB_1RE0RC_0RF1LD_1LE0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12380_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LB_1LE0LG_1RB0LB_1LD0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD0RB_1RE0RG_1LB0RB_1RD0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12380_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_0RE0LF_0LG1LA_1LC1RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD0RC_0LE0RF_0RG1RA_1RC1LE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12380_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_1LE1RC_0LF0LB_0RA0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD0RC_1RE1LC_0RF0RB_0LA0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12380_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_1LE1RC_0LF0LB_1RG0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD0RC_1RE1LC_0RF0RB_1LG0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12380_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_1RE0LC_0LF0RA_1RA0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12380_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_1RE0LC_1LG0RA_0RE---_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12380_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_1RE0LC_1LG0RA_0RE---_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12380_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_1RE0LC_1LG0RA_0RE---_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12380_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_1RE0LC_1LG0RA_0RE---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12380_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_1RE0RE_0RA0LB_0LD0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_12380_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LD_0LE0LC_1LF0RA_1RA0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD0RD_0RE0RC_1RF0LA_1LA0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12380_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1LB_1RE1RB_1RB1RE_1RA0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
