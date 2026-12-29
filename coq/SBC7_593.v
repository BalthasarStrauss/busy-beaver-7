(* SBC7_593.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 593) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_593_00 : ~halts (TM_from_str "1RB---_1LC0LD_0RF1LD_1LE1RC_1RB0LB_1RG0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0LF1RD_1RE1LC_1LB0RB_1LG0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_593_01 : ~halts (TM_from_str "1RB---_1LC0LD_1LA0LB_0LF0RE_1LF1RA_0RG1RB_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_593_02 : ~halts (TM_from_str "1RB---_1LC0LD_1LA1LD_1LE0RE_1RF1LF_0LB0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RA1RD_1RE0LE_1LF1RF_0RB0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_593_03 : ~halts (TM_from_str "1RB---_1LC0LD_1LA1LD_1LE0RE_1RF1LF_0LB0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RA1RD_1RE0LE_1LF1RF_0RB0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_593_04 : ~halts (TM_from_str "1RB---_1LC0LD_1LD0RD_0LE0RE_1RF1LG_0RC0LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RD0LD_0RE0LE_1LF1RG_0LC0RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_593_05 : ~halts (TM_from_str "1RB---_1LC0LD_1LE0LD_0LC1RG_0LF0LG_1RE0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RE0RD_0RC1LG_0RF0RG_1LE0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_593_06 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LA_0RB0LE_1RF0LB_0LG0RF_0RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RE1RA_0LB0RE_1LF0RB_0RG0LF_0LE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_593_07 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LA_0RD0LE_1RF0LB_0LG0RF_0RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RE1RA_0LD0RE_1LF0RB_0RG0LF_0LE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_593_08 : ~halts (TM_from_str "1RB---_1LC0LD_1LF0RD_0LG1RE_0RC0LB_0LG0LA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RF0LD_0RG1LE_0LC0RB_0RG0RA_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_593_09 : ~halts (TM_from_str "1RB---_1LC0LD_1LG0RD_1LF1RE_0RD0RA_0LC0RG_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RG0LD_1RF1LE_0LD0LA_0RC0LG_1LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_593_10 : ~halts (TM_from_str "1RB---_1LC0LD_1LG0RD_1LF1RE_0RD0RA_0LC1RB_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RG0LD_1RF1LE_0LD0LA_0RC1LB_1LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_593_11 : ~halts (TM_from_str "1RB---_1LC0LD_1LG1LA_0LG0RE_1RF1LC_0RC0LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RG1RA_0RG0LE_1LF1RC_0LC0RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_593_12 : ~halts (TM_from_str "1RB---_1LC0LD_1LG1LD_1LE0RE_1RF1LF_0LB0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RG1RD_1RE0LE_1LF1RF_0RB0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_593_13 : ~halts (TM_from_str "1RB---_1LC0LD_1LG1RD_0LF1LE_1RC0LF_0LG0RF_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RG1LD_0RF1RE_1LC0RF_0RG0LF_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_593_14 : ~halts (TM_from_str "1RB---_1LC0LD_1RC0RD_0RF1LE_0LB0RC_0LA1RG_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.
