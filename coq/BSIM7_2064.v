(* BSIM7_2064.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2064) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=167024085324768 ops=29570974 p=12 *)
Lemma bsim_2064_00 : halts (TM_from_str "1RB1LA_1RC0LF_0RD0RG_1LD0RE_0RA1LE_0LB1LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29570990). vm_cast_no_check (eq_refl (Some true)). Qed.
