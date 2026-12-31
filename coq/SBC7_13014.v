(* SBC7_13014.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13014) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13014_00 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE1RF_1LC1RE_1RB1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_13014_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RD_0LE0RG_1RA1LF_0LC0RD_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13014_02 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RE_0LE0LD_0LG0LF_0RG1LC_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LE_0RE0RD_0RG0RF_0LG1RC_1LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13014_03 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RE_1RE0LD_0RF1RC_0LC1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13014_04 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_0LE1RA_1LC1RF_1LC1RB_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13014_05 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1LC1RA_0RF1RD_0LD0LB_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13014_06 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1RE1RA_1LC1RF_1LC1RB_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_13014_07 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RB_1LE1LB_1RB1RF_1LD0LF_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13014_08 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1LE_0LE0RE_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD1RE_0RE0LE_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13014_09 : ~halts (TM_from_str "1RB---_0RC1LC_0LD0RC_1RE1LG_0RF0LC_1LC1LA_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_0RD0LC_1LE1RG_0LF0RC_1RC1RA_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13014_10 : ~halts (TM_from_str "1RB---_0RC1LD_0LD0LA_0RE0LG_0RF0LC_1LA0LA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0RD0RA_0LE0RG_0LF0RC_1RA0RA_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13014_11 : ~halts (TM_from_str "1RB---_0RC1LD_0LD1LE_0RE0LG_0RF0LC_1LA0LA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0RD1RE_0LE0RG_0LF0RC_1RA0RA_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13014_12 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1LB---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1RB---_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13014_13 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1RE1LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1LE1RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_13014_14 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF1RE_1LB0LB_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF1LE_1RB0RB_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
