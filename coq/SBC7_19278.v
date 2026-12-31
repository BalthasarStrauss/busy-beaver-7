(* SBC7_19278.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19278) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_19278_00 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD0RA_0RF0LE_0LF0LC_1RF1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_19278_01 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD0RA_0RF0LE_0LF0LC_1RF1RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19278_02 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD0RA_0RF0LE_1RA0LF_1LD1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19278_03 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD1RC_1RE0LE_0LC0RF_1RA0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19278_04 : ~halts (TM_from_str "1RB0RG_1RC0RG_1RD1RC_0LE0RB_1LF1RE_0RE0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19278_05 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD0RB_0LE0LD_1LF0LA_1LA1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RB_1RD0LB_0RE0RD_1RF0RA_1RA1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19278_06 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD0RF_0LE0LE_1RA1LC_---1LE_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19278_07 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD0RG_1LE1RD_1LA1LF_1LE0LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RB_1RD0LG_1RE1LD_1RA1RF_1RE0RE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19278_08 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD1RF_0LE0LE_1RA1LC_---0RG_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19278_09 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD0RG_1LE0LG_1LA1LF_1LE0LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD0LG_1RE0RG_1RA1RF_1RE0RE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19278_10 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD0RG_1LE1RD_1LA1LF_1LE0LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD0LG_1RE1LD_1RA1RF_1RE0RE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19278_11 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1RA_0RE0RC_1RF0LF_1LE1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19278_12 : ~halts (TM_from_str "1RB0RG_1RC1LC_0LD0RA_1LE1RD_1RG0LF_---0LD_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19278_13 : ~halts (TM_from_str "1RB0RG_1RC1LC_0LD0RA_1LE1RD_1RG0LF_---0LD_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19278_14 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0RA_1RG0LE_---0LF_1LD1RC_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
