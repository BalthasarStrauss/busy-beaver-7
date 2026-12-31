(* SBC7_16909.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16909) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16909_00 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD1RE_1LA0RG_0RD0LF_1RB0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16909_01 : ~halts (TM_from_str "1RB1RE_0LB0RC_1RD1LE_0LA0RG_0LF0RE_1LC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0LC_1LD1RE_0RA0LG_0RF0LE_1RC0RF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16909_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_0LD1RD_0LE0LE_1RF1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16909_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_0LD1RD_0LE0RB_1RF1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16909_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD---_0RA1LF_0RG0LD_0LE0LG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB1RC_1RD---_0LA1RF_0LG0RD_0RE0RG_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16909_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RD0RF_0RG1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16909_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RD0RF_1RG1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16909_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RD0RF_1RG1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16909_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RD0RF_1RG1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16909_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RF0RA_0RG---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16909_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RF0RA_0RG---_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16909_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RF0RA_0RG---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16909_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RF0RA_0RG---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16909_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_0RF0RA_0RG0RD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16909_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_1LF0RA_0RD1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
