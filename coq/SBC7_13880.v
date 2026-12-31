(* SBC7_13880.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13880) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13880_00 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RF_1RF0LB_0RD---_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13880_01 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RF_1RF0LB_0RD---_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13880_02 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13880_03 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LD_1LA0RB_0LF---_1LG0RB_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD0RD_1RA0LB_0RF---_1RG0LB_1LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13880_04 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LD_1LA0RB_0LF---_1LG0RB_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD0RD_1RA0LB_0RF---_1RG0LB_1LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13880_05 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LF_1LA1RB_1LC---_0LG1RA_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13880_06 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LF_1LA1RB_1LC---_1LG0RB_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13880_07 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0RG_1LE1RA_1RD0LF_0LA0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13880_08 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD0RG_1LA---_1LF0LB_0LA1LF_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1RD0LG_1RA---_1RF0RB_0RA1RF_0LF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13880_09 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD0RG_1LA---_1LF0LB_0LA1LF_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1RD0LG_1RA---_1RF0RB_0RA1RF_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13880_10 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD0RG_1LA---_1LF1LD_0LA1LF_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1RD0LG_1RA---_1RF1RD_0RA1RF_0LF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13880_11 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD0RG_1LA---_1LF1LD_0LA1LF_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RC_1RD0LG_1RA---_1RF1RD_0RA1RF_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13880_12 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1LE_0LA0RG_0RF1RD_0LB1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13880_13 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RA_0LA0RA_0RF1LE_0RG1RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13880_14 : ~halts (TM_from_str "1RB0LE_0RC0LC_1LD1RA_0LA0RG_0RF1LE_0LB1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
