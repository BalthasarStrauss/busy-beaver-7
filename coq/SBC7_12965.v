(* SBC7_12965.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12965) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12965_00 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1RE1RC_0RF0RC_0RB1RF_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12965_01 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0RD_0LG1LA_0LF0RC_0RB0LD_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RG0LD_0RG1RA_0RF0LC_0LB0RD_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12965_02 : ~halts (TM_from_str "1RB---_1LC0RE_0RD0LC_0LB1LA_1RF0LC_0LG0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12965_03 : ~halts (TM_from_str "1RB---_1LC0RE_0RD0LC_0LE0LG_1RD0LF_1RG1LC_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12965_04 : ~halts (TM_from_str "1RB---_1LC0RE_0RD1RD_1LF1LB_0LA1RC_1LG0LC_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LD1LD_1RF1RB_0RA1LC_1RG0RC_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_12965_05 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RE1LB_0RA1RF_0RC0RG_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011000 d1a=- *)
Lemma sbc7_12965_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RB0RF_0LG1RD_0RA1LE_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LB0LF_0RG1LD_0LA1RE_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [0] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12965_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0RB0LD_0RF1LC_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_12965_08 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0RD_0RG0LE_1LF1RC_1LG1LB_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LB0LD_0LG0RE_1RF1LC_1RG1RB_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12965_09 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LD_0RE0RG_0RF0LE_0LB0RA_1RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12965_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LD_0RE1RG_0RF0LE_0LB0RA_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12965_11 : ~halts (TM_from_str "1RB---_1LC0RE_1RE1LD_0RE1RB_0RF0LB_0LG0RA_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12965_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE0RG_0RF0LB_0LB0RA_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12965_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE0RG_0RF0LE_0LG0RA_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12965_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE1RB_0RF0LC_0LG0RA_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
