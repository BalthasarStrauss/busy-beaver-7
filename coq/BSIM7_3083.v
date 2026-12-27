(* BSIM7_3083.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3083) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44793875096144 ops=36866511 p=12 *)
Lemma bsim_3083_00 : halts (TM_from_str "1RB1LC_0LA1RD_0LD0LE_0RE1RA_0LF0RA_1LG---_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36866527). vm_cast_no_check (eq_refl (Some true)). Qed.
