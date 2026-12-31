(* SBC7_14212.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14212) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14212_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA1RB_1RE---_1LA0RG_1LA1RC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14212_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA1RB_1RE---_1LA0RG_1LA1RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14212_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA1RB_1RE---_1LA0RG_1LA1RC_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14212_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RE0LD_1RA1LE_0LF0LG_0RA1RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14212_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RE1LA_0LB0RC_1LD0LA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_0LE1RA_0RB0LC_1RD0RA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A C [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14212_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RE1LA_0LB0RC_1LD0LA_0LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_0LE1RA_0RB0LC_1RD0RA_0RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A C [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14212_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RE1RB_1LE1RC_0LA0RF_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14212_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RE1RB_1LE1RC_0LA0RG_0RD1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14212_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG0LD_1RE---_1LA0LF_1LA1RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14212_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG0LD_1RE---_1LA0RG_0RB1RC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14212_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG0LD_1RE---_1LA0RG_1LA1RC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14212_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG0LD_1RE---_1LA0RG_1LA1RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14212_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG0RB_1RE---_1LA0LF_0RB1RC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14212_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG0RB_1RE---_1LA0LF_1LA1RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14212_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG0RB_1RE---_1LE0LF_1LA1RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
