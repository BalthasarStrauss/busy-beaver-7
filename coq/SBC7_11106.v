(* SBC7_11106.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11106) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11106_00 : ~halts (TM_from_str "1RB1RC_1LC---_1LE0LD_0RD1LC_1RF1RA_1RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11106_01 : ~halts (TM_from_str "1RB1RC_1LC---_1LE0LD_1RE1LC_1RF1RA_1RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11106_02 : ~halts (TM_from_str "1RB1RC_1LC---_1LE0RD_0RG0LB_1RF0RD_0RC0RG_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11106_03 : ~halts (TM_from_str "1RB1RC_1LC---_1LE0RD_1RF0LC_1RC0LA_1RC0RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11106_04 : ~halts (TM_from_str "1RB1RC_1LC---_1LF1RD_0RE0LC_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11106_05 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RA_1LE0LC_1LF1LE_1RC0LG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD0LA_1RE0RC_1RF1RE_1LC0RG_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11106_06 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RA_1LE0RA_1LF1LE_0LA0LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD0LA_1RE0LA_1RF1RE_0RA0RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11106_07 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RA_1LE0RA_1LF1LE_1RC0LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD0LA_1RE0LA_1RF1RE_1LC0RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11106_08 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RA_1LE0RA_1LF1LE_1RD0LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD0LA_1RE0LA_1RF1RE_1LD0RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11106_09 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RA_1LE0RG_1LF1LE_1LC0LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD0LA_1RE0LG_1RF1RE_1RC0RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11106_10 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RA_1LE1LA_1LF1LE_0LA0LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD0LA_1RE1RA_1RF1RE_0RA0RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11106_11 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RA_1LE1LA_1LF1LE_1RC0LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD0LA_1RE1RA_1RF1RE_1LC0RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11106_12 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RA_1LE1LA_1LF1LE_1RD0LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD0LA_1RE1RA_1RF1RE_1LD0RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_11106_13 : ~halts (TM_from_str "1RB1RC_1LC---_1RD1LD_0LE1RF_1LC0RD_0RA1RG_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11106_14 : ~halts (TM_from_str "1RB1RC_1LC---_1RD1LD_1LE0RG_0LF1LE_0LG0LD_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD1RD_1RE0LG_0RF1RE_0RG0RD_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
