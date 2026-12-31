(* SBC7_18769.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18769) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18769_00 : ~halts (TM_from_str "1RB0LG_0RC0RC_1RD0RG_1LE1RB_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18769_01 : ~halts (TM_from_str "1RB0LG_0RC0RC_1RD1RG_1LE0RB_1LA0LF_0LD---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C D [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18769_02 : ~halts (TM_from_str "1RB0LG_0RC0RD_0LD1RA_0RE0RF_1LF1LB_0LA---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18769_03 : ~halts (TM_from_str "1RB0LG_0RC0RD_0LD1RA_0RE0RF_1LF1LB_0LA---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18769_04 : ~halts (TM_from_str "1RB0LG_0RC0RD_0LD1RA_0RE0RF_1LF1LG_0LA---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18769_05 : ~halts (TM_from_str "1RB0LG_0RC0RD_0LD1RA_0RE0RF_1LF1RA_0LA---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18769_06 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RA_1LE---_0LF1LB_1RC0RD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0LA_1RE---_0RF1RB_1LC0LD_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18769_07 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RB_1LE1RA_0LF---_0RC0LA_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18769_08 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD0RA_1LE0RC_1LG0LF_1LE---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD0LA_1RE0LC_1RG0RF_1RE---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=011111 d1a=- *)
Lemma sbc7_18769_09 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD0RA_1LE0RC_1LG1LF_0LE---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD0LA_1RE0LC_1RG1RF_0RE---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18769_10 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD0RF_0LE0LC_1RF0LC_1RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18769_11 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD---_1LA1RB_1LF0LB_0LA0LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD---_1RA1LB_1RF0RB_0RA0RF_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_18769_12 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0LC_1LA1RD_0RF---_1RG0LG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18769_13 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RA_1LD0RF_0LG---_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18769_14 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RA_1LD0RF_0LG---_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
