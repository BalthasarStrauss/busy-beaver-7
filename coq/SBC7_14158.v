(* SBC7_14158.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14158) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14158_00 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD0LA_0RE---_1LF0LA_0LG0RA_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD0RA_0LE---_1RF0RA_0RG0LA_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14158_01 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD0RB_1LE1LB_1RD1LF_1LG---_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD0LB_1RE1RB_1LD1RF_1RG---_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14158_02 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD0RF_0RE---_1LF1LB_0LG1RB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD0LF_0LE---_1RF1RB_0RG1LB_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14158_03 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1LG_1RE0LB_1LA0LC_1RC1LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1RG_1LE0RB_1RA0RC_1LC1RE_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14158_04 : ~halts (TM_from_str "1RB0LF_0RC0LB_0LD1RF_1RE---_1LA1LB_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_14158_05 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD0LC_1RE0LB_1LA1RC_1LE1LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_14158_06 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD0LC_1RE0LG_1LA1RC_1LE1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_14158_07 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD0LC_1RE0RD_1LA1RC_1LE1LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_14158_08 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD0LC_1RE1LG_1LA1RC_1LE1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14158_09 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD1RF_1LE---_0RA1RB_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14158_10 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD1RF_1LE---_0RA1RB_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14158_11 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD1RF_1LE0RB_1RA1RB_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14158_12 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD1RF_1LE0RB_1RA1RB_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14158_13 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD1RF_1LE0RG_1RA1RB_0RD1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14158_14 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD1RF_1LE0RG_1RA1RB_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
