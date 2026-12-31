(* SBC7_13650.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13650) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13650_00 : ~halts (TM_from_str "1RB0LD_0RC0LG_0LD1RA_1RE0LB_1LF---_0RB0LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_13650_01 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD0LA_0RE1LB_1LE1RF_---1LB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD0RA_0LE1RB_1RE1LF_---1RB_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_13650_02 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD0LA_0RE1LB_1LF---_1LF0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD0RA_0LE1RB_1RF---_1RF0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_13650_03 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD0LA_0RE1LB_1LF---_1LF1RD_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD0RA_0LE1RB_1RF---_1RF1LD_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13650_04 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD0LA_1RE1LB_1LF---_1LB1LE_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD0RA_1LE1RB_1RF---_1RB1RE_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13650_05 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD0LA_1RE1LB_1LF---_1LG1LF_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD0RA_1LE1RB_1RF---_1RG1RF_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13650_06 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD0RB_1LE0RA_1LF---_1RF1LB_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D C [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13650_07 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0RD_0LE1LF_1RB1LC_0RB---_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0LD_0RE1RF_1LB1RC_0LB---_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13650_08 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD1LE_0LE1LB_1RE1LF_0LA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD1RE_0RE1RB_1LE1RF_0RA0LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13650_09 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD1LE_0LE1LB_1RE1LF_0LA0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD1RE_0RE1RB_1LE1RF_0RA0LF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13650_10 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD1RA_1RE0LB_1LF1LF_0RB0LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13650_11 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD1RB_0LE0RA_1LA1LF_0LA0LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD1LB_0RE0LA_1RA1RF_0RA0RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13650_12 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE0RA_0LA0LF_1LG---_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE0LA_0RA0RF_1RG---_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13650_13 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE1LB_0LA0LF_1LG---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE1RB_0RA0RF_1RG---_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13650_14 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RA_1LE1LB_0LA0LF_1LG---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD0LA_1RE1RB_0RA0RF_1RG---_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
