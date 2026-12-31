(* SBC7_17268.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17268) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17268_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_0RD0RD_0LE1RA_1RD0LF_1LE1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17268_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_0RD1LC_0LE0LF_1RF1LC_1LE1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17268_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LB0RD_0LE1RA_1RD0LF_1LE1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17268_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LC0LD_1LE---_0LF1LE_1RF1RB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17268_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LC0LD_1LE---_0LF1LE_1RF1RB_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17268_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LC0LD_1RB0LE_1LF1RC_1LD1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RC0RD_1LB0RE_1RF1LC_1RD1RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17268_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LC0LD_1RB1LE_1LF0LD_1LD1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RC0RD_1LB1RE_1RF0RD_1RD1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17268_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0LD_1LE---_0LF1LE_1RF1RB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17268_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0LD_1LE---_0LF1LE_1RF1RB_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17268_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0RE_1LE1LB_1RF0LC_0LB1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F B [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_17268_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RE_0LE0RB_1RA0LF_1LD0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100001 d1=100101 d1a=- *)
Lemma sbc7_17268_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17268_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD---_1LE0RF_1LA0RF_0RA0LG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17268_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD---_1LE0RF_1LA0RF_0RA1LE_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17268_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LC_0LE---_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
