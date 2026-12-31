(* SBC7_15386.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15386) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15386_00 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LF_1RA1RE_0RC0RE_1LB1LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15386_01 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LF_1RA1RE_0RC0RE_1LB1LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15386_02 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LG_0LF1RE_0RC0RB_---0RG_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15386_03 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LG_0LF1RE_0RC1RB_---0RG_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15386_04 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LG_1LF1RE_0RC0RB_---0LA_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15386_05 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LG_1LF1RE_0RC1RB_---0LA_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15386_06 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD---_1RE1LG_1RF0RF_0RG0LB_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD---_1LE1RG_1LF0LF_0LG0RB_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15386_07 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LA_0LE0LG_0RF0LD_1LA1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RA_0RE0RG_0LF0RD_1RA1LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [0] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15386_08 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LD_1LA0LB_0RF0RG_1LB1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RD_1RA0RB_0LF0LG_1RB1LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15386_09 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LG_1LA0RF_1RD---_1RG0LC_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RG_1RA0LF_1LD---_1LG0RC_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15386_10 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RB_1RE0LE_0RF1RG_1LC1RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15386_11 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RC_1LA0RF_1RD---_0RG0LC_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LC_1RA0LF_1LD---_0LG0RC_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15386_12 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RC_1LA0RF_1RD---_0RG0LE_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LC_1RA0LF_1LD---_0LG0RE_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15386_13 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LG_1RE0LE_0RF0RB_1LC1RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15386_14 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RF_1RA1LD_0RF0RG_0LC0RA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
