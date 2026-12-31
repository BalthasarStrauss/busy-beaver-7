(* SBC7_13761.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13761) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_13761_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0LE_1LF0LG_1LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0RE_1RF0RG_1RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13761_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RD_1LF0LG_1LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LD_1RF0RG_1RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13761_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LC_1LG0LF_0LD---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RC_1RG0RF_0RD---_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_13761_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LF0LE_1LC0RF_1LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RF0RE_1RC0LF_1RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13761_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1RF1LE_1LA0LG_0LD0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1LF1RE_1RA0RG_0RD0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13761_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1RF1LE_1LA0LG_0LD0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1LF1RE_1RA0RG_0RD0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13761_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_0LF1RE_1RD---_0RC0LG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13761_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_0LF1RE_1RD---_1RG0LG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13761_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_0LG1LE_0RE0LF_1LA---_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13761_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB0LE_0RF0RG_1LE0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13761_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0LF0LC_1LG1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13761_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RE0LF_0LG---_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13761_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RE0LF_0RG---_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13761_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RE0LF_1RG---_0LG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13761_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RE1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
