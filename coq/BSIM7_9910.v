(* BSIM7_9910.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9910) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=234245298320078 ops=43311801 p=12 *)
Lemma bsim_9910_00 : halts (TM_from_str "1RB1LE_0LC1LG_1LA1LD_0RA0RD_1LF---_0LB0RA_0RG1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43311817). vm_cast_no_check (eq_refl (Some true)). Qed.
