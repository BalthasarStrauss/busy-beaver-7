(* BSIM7_9051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=234245164436434 ops=41411847 p=12 *)
Lemma bsim_9051_00 : halts (TM_from_str "1RB1RD_1LC1RG_0LE0LD_0LB0LD_0RF1RE_0RA1LD_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41411863). vm_cast_no_check (eq_refl (Some true)). Qed.
