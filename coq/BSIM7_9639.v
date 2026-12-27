(* BSIM7_9639.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9639) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51158530578 ops=26572176 p=12 *)
Lemma bsim_9639_00 : halts (TM_from_str "1RB0RF_1LC1RA_---1LD_0LE0LB_1LA1RB_1RA1LG_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26572192). vm_cast_no_check (eq_refl (Some true)). Qed.
