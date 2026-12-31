(* SBC7_18676.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18676) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18676_00 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RD1RC_1LE0RA_1RD0LF_1LE0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18676_01 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RD1RC_1LE0RA_1RD0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18676_02 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RE0RD_0RB---_1LA1LG_1LA0LB_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18676_03 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RE0RD_0RB0LF_1LA---_1LA1LB_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18676_04 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RE0RD_0RB0LF_1LD---_1LA1LB_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18676_05 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RF0LD_0LE---_0RB0RE_1LA0LB_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18676_06 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RF0LD_0LE---_0RB0RE_1LA0LB_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18676_07 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RF0LD_0RE---_0RB0RE_1LA0LB_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18676_08 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RF0LD_1RE---_0RB0RE_1LA0LB_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18676_09 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RF1LD_0RE---_0RB0RE_1LA0LB_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18676_10 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RF1LD_1LE0RB_0LC1RA_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LG_1LF1RD_1RE0LB_0RC1LA_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18676_11 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RF1LD_1RE---_0RB0RE_1LA0LB_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18676_12 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RG1RD_1LE0RE_0RB0LF_1LA0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18676_13 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RG1RD_1LE0RE_0RB0LF_1LA0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18676_14 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RD1RD_0RE0LG_1LA1RF_1RD0LB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
