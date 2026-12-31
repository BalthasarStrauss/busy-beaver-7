(* SBC7_15022.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15022) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15022_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_1LC1RD_1RE1RA_0LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15022_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_1LC1RF_1RE1RA_0LA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15022_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_1LE0LG_1RB0RA_0LB1LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0RD_1RE0RG_1LB0LA_0RB1RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_15022_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_1LE0LG_1RB0RA_0LB1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0RD_1RE0RG_1LB0LA_0RB1RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15022_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE0LD_1LE0LG_1RB0RA_0LB1LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE0RD_1RE0RG_1LB0LA_0RB1RE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15022_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LF0LD_1LE1LG_1LF0LC_1RB0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0RF0RD_1RE1RG_1RF0RC_1LB0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15022_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RB1LD_1RC1LE_1LF0LG_0RE1LF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LB1RD_1LC1RE_1RF0RG_0LE1RF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15022_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RC1LD_1LE---_1RB0LB_0RG1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LC1RD_1RE---_1LB0RB_0LG1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15022_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RC1LD_1LE1LF_0RD0LB_1RB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LC1RD_1RE1RF_0LD0RB_1LB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15022_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RC1RD_0LB1LE_---0LF_1LG1LD_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LC1LD_0RB1RE_---0RF_1RG1RD_1LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F B [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_15022_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RD0LB_1LE0LD_0LF0RC_1RA0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [1] [1] [0;1;0] [1] [0;0;1;0;1;0] [0;0;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15022_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RD1LB_1LG1RE_1RC0LF_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15022_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RD1LC_0RG1LE_1RF0LC_0LA1RD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15022_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RD1LC_0RG1LE_1RF0LC_1LB1RD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15022_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RD1LC_1RG1LE_1RF0LC_0LA1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
