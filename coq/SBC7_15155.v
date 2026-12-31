(* SBC7_15155.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15155) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15155_00 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RA_0LE1RE_1RF0LF_1RC0LB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15155_01 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RG_0LE---_0RA1LF_1LB1LA_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15155_02 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RG_0LE---_0RA1LF_1LB1LA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15155_03 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RG_0LE---_0RA1LF_1LE1LA_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15155_04 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1LE_0LE---_0RA1LF_0RG1LA_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15155_05 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1LE_0LE---_0RA1LF_0RG1LA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15155_06 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1LE_0LE---_0RA1LF_1LB1LA_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15155_07 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1LE_0LE---_0RA1LF_1LE1LA_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15155_08 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1LE_0LE---_0RA1LF_1RF1LA_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_15155_09 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1LE_0LE---_0RA1LF_1RF1LA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_15155_10 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RA_0LE0RF_1LB1LF_0LC0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15155_11 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RA_0LE1RC_1RF0LF_1RC0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15155_12 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RA_0LE1RC_1RF0LF_1RC0LB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_15155_13 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RE_0LE0RF_1LB1LF_0LC0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_15155_14 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD0RA_1LE0RF_1RC0RF_1LC0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_0RD0LA_1RE0LF_1LC0LF_1RC0RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
