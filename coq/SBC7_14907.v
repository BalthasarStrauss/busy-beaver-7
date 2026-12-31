(* SBC7_14907.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14907) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14907_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LD_0RE---_0LF1LA_1LG0LD_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RD_0LE---_0RF1RA_1RG0RD_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14907_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LD_0RE---_0LF1LA_1LG0LF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RD_0LE---_0RF1RA_1RG0RF_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14907_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LD_0RE0LF_0LF1LA_1LG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RD_0LE0RF_0RF1RA_1RG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14907_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LB_1RB0LF_0RA1RB_1LG0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RB_1LB0RF_0LA1LB_1RG0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14907_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LB_1RB0LF_0RD0LE_0LB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RB_1LB0RF_0LD0RE_0RB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14907_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LB_1RB0LF_0RD1RB_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RB_1LB0RF_0LD1LB_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14907_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LB_1RB0LF_0RD1RB_0LG0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RB_1LB0RF_0LD1LB_0RG0RB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14907_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LB_1RB0LF_1RF1RB_0LB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RB_1LB0RF_1LF1LB_0RB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14907_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0RB---_1RF0LB_0RG0RG_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14907_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE1LD_1LE---_1RF0LB_0RG0RG_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14907_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1LD_0LE0RE_0LB1RB_1LG1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF1RD_0RE0LE_0RB1LB_1RG1LE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14907_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1LD_0LE1LG_0LB1RB_1RE0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF1RD_0RE1RG_0RB1LB_1LE0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_14907_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1LD_1LA---_0RG0LC_0LE1LE_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF1RD_1RA---_0LG0RC_0RE1RE_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14907_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1RD_0LA1LE_1RB0LC_1LE0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RF1LD_0RA1RE_1LB0RC_1RE0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14907_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LF1RD_1RG0LE_0RC1RF_0LD---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
