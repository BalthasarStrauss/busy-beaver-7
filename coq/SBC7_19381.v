(* SBC7_19381.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19381) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19381_00 : ~halts (TM_from_str "1RB1LB_1RC0LC_0RD0RF_1LE1RB_0LB1LG_0LD0RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_19381_01 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RG_1LG1LE_0RB1LF_1RG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RC_1RD0LG_1RG1RE_0LB1RF_1LG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0] [1] [0;0;1;1] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19381_02 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RE_1LE0LF_1LF1LG_0RG0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA1LE_1RE0RF_1RF1RG_0LG0RA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19381_03 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB0LD_0LG0LF_0LD0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB0RD_0RG0RF_0RD0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19381_04 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB0LD_0LG0LF_0LD0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB0RD_0RG0RF_0RD0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19381_05 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB0LD_0RD0LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB0RD_0LD0RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19381_06 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB1LD_0LC0LF_1LB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB1RD_0RC0RF_1RB0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19381_07 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB1LD_0LC0LF_1LB1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB1RD_0RC0RF_1RB1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19381_08 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RC_1LB1RF_0LA1RE_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19381_09 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RF_1LB1RG_1RF1LB_0LG---_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19381_10 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RC_1LB0RB_0LG1LF_1LG0LA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_19381_11 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD0LC_1RE0RG_1RF0RB_0RG0LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D E [0] [0] [1;0;0] [0] [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_19381_12 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD0LC_1RE0RG_1RF0RB_1RG0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D E [0] [0] [1;0;0] [0] [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_19381_13 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD0LC_1RE1RG_1RF0RB_1RG0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D E [0] [0] [1;0;0] [0] [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19381_14 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RE_0RF0LA_0LA0RB_1LG0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LE_0LF0RA_0RA0LB_1RG0RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E B D [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.
