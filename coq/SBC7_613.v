(* SBC7_613.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 613) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_613_00 : ~halts (TM_from_str "1RB---_1LC0LG_0RE0LD_1RE0LG_1LF0RA_0RC0RB_1LD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_613_01 : ~halts (TM_from_str "1RB---_1LC0LG_0RF0LD_0LE0RB_1RC1LF_1LD1RC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0LF0RD_0RE0LB_1LC1RF_1RD1LC_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_613_02 : ~halts (TM_from_str "1RB---_1LC0LG_0RF0LD_1LE0LA_1RF1LF_1RB0LG_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_613_03 : ~halts (TM_from_str "1RB---_1LC0LG_0RF0RD_0RE1RD_1LE1LB_0LA0LF_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0LF0LD_0LE1LD_1RE1RB_0RA0RF_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_613_04 : ~halts (TM_from_str "1RB---_1LC0LG_0RF1RD_0LE1RE_1RC0LC_1LD1RA_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_613_05 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0RD_1LF0RE_1RD0LA_1RD1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD0LD_1RF0LE_1LD0RA_1LD1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_613_06 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0RD_1LF0RE_1RD0RE_1RD1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD0LD_1RF0LE_1LD0LE_1LD1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_613_07 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE0LG_0LG0RF_0RA0LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RB_1LE0RG_0RG0LF_0LA0RF_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_613_08 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE0LG_0LG0RF_0RA1RB_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RB_1LE0RG_0RG0LF_0LA1LB_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_613_09 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE0LG_1LF0RF_0RA0LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RB_1LE0RG_1RF0LF_0LA0RF_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_613_10 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE0LG_1LF0RF_0RA1RB_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RB_1LE0RG_1RF0LF_0LA1LB_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_613_11 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE0LG_1RC0RF_0RA0LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RB_1LE0RG_1LC0LF_0LA0RF_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_613_12 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE0LG_1RC0RF_0RA1RB_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RB_1LE0RG_1LC0LF_0LA1LB_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_613_13 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE1RC_0LG0RF_0RA0LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RB_1LE1LC_0RG0LF_0LA0RF_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_613_14 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE1RC_0LG0RF_0RA1RB_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RB_1LE1LC_0RG0LF_0LA1LB_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
