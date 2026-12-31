(* SBC7_17069.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17069) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17069_00 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LG1LD_0LE0LB_0RF0LA_1LE1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RC_1RG1RD_0RE0RB_0LF0RA_1RE1LF_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17069_01 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LG1LD_1LE0LB_0RF0LA_1LE1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RC_1RG1RD_1RE0RB_0LF0RA_1RE1LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17069_02 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LG1LD_1LE0LB_0RF0LA_1LE1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RC_1RG1RD_1RE0RB_0LF0RA_1RE1LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17069_03 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LG1LD_1LE0LB_0RF0LA_1LE1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RC_1RG1RD_1RE0RB_0LF0RA_1RE1LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17069_04 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LG1LD_1LE0LB_0RF0LA_1LE1RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RC_1RG1RD_1RE0RB_0LF0RA_1RE1LF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17069_05 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LG1LD_1LE0LB_0RF0LA_1LE1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RC_1RG1RD_1RE0RB_0LF0RA_1RE1LF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17069_06 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LG1LD_1LE0LB_0RF0LA_1LE1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RC_1RG1RD_1RE0RB_0LF0RA_1RE1LF_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17069_07 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RA0LD_0LB1LF_1RF---_1RA0RG_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17069_08 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RD1LD_1RA0LF_0RC0LC_1LG0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17069_09 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RD1LD_1RA0LG_0RC1RF_0LG---_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17069_10 : ~halts (TM_from_str "1RB1RE_1LC0LD_0RD1LD_1RA0LG_0RC1RF_0LG---_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17069_11 : ~halts (TM_from_str "1RB1RE_1LC0LD_1LF1RD_0RF1RE_0RC0LE_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101011 d1=111011 d1a=- *)
Lemma sbc7_17069_12 : ~halts (TM_from_str "1RB1RE_1LC0LE_---0LD_0RA1LA_0RF1LF_1RD0LG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;1;0] [0] [1;0;1;0;1;1] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17069_13 : ~halts (TM_from_str "1RB1RE_1LC0LE_0LD0LB_1RA1RB_0RG0RF_0RD0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17069_14 : ~halts (TM_from_str "1RB1RE_1LC0LE_0RG0LD_1RA0LA_0LD0RF_1RC---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
