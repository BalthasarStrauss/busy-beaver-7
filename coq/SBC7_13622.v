(* SBC7_13622.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13622) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13622_00 : ~halts (TM_from_str "1RB0LD_0LC0RG_0LA1RD_0RE0LC_1LC0RF_1LA---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13622_01 : ~halts (TM_from_str "1RB0LD_0LC0RG_0LF1LD_0RE0LG_1LB0RC_1LA1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_0RF1RD_0LE0RG_1RB0LC_1RA1RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13622_02 : ~halts (TM_from_str "1RB0LD_0LC0RG_0LF1RD_1LE0LF_0RD1LE_1LA0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_0RF1LD_1RE0RF_0LD1RE_1RA0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13622_03 : ~halts (TM_from_str "1RB0LD_0LC0RG_0LG1RD_0RE0RB_1LF1RA_0LA---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13622_04 : ~halts (TM_from_str "1RB0LD_0LC0RG_0RD1RC_1LE0RA_0LF---_1LC1LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13622_05 : ~halts (TM_from_str "1RB0LD_0LC0RG_0RD1RD_0RE0LG_1LF1RA_0LA---_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13622_06 : ~halts (TM_from_str "1RB0LD_0LC0RG_0RE1RD_0RE0LC_1LF1RA_0LA---_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13622_07 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LA0LD_0LE1RE_0RF1RC_0RB0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13622_08 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LA0LD_0LE1RE_0RF1RC_0RB0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13622_09 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LA0LD_0LE1RE_0RF1RF_0RB0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13622_10 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LA0LD_0LE1RE_0RF1RF_0RB0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13622_11 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LA0LD_0LE1RE_0RF1RF_0RB1RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13622_12 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LA0LD_0LE1RE_0RF1RG_0RB0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_13622_13 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LA1LD_1LE---_0RF1LB_1RC1RB_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RA1RD_1RE---_0LF1RB_1LC1LB_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_13622_14 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LA1LD_1LE---_0RF1LB_1RC1RB_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RA1RD_1RE---_0LF1RB_1LC1LB_0LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
